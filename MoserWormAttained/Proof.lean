/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import MoserWormAttained.Defs
import Mathlib

open scoped EuclideanGeometry

noncomputable instance Module.orientedEuclideanSpaceFinTwo : Module.Oriented ℝ ℝ² (Fin 2) :=
  ⟨Basis.orientation <| PiLp.basisFun 2 _ _⟩

instance fact_finrank_euclideanSpace_fin_two : Fact (Module.finrank ℝ ℝ² = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

private theorem MoserWorm.disc_mem_worm_covers : Metric.closedBall (0 : ℝ²) 0.5 ∈ MoserWorm.WormCovers := by
  refine ⟨measurableSet_closedBall, ?_⟩
  rintro w ⟨f, hf, rfl⟩
  refine ⟨LinearIsometryEquiv.refl ℝ _, f ⟨1/2, by constructor <;> norm_num⟩,
    LinearEquiv.det_refl .., ?_⟩
  rintro _ ⟨t, rfl⟩
  refine ⟨f t - f ⟨1/2, by constructor <;> norm_num⟩, ?_, by simp⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  have h := hf.dist_le_mul t ⟨1/2, by constructor <;> norm_num⟩
  simp only [NNReal.coe_one, one_mul] at h
  rw [dist_eq_norm] at h
  refine h.trans ?_
  obtain ⟨t, ht1, ht2⟩ := t
  simp only [Subtype.dist_eq, Real.dist_eq]
  rw [abs_le]
  constructor <;> linarith


/-!
# Attainment of the Minimal Area in Moser's Convex Worm Problem

This file proves `MoserWorm.convex_mosers_worm_problem_bound_attained`: there exists a convex
worm cover in `ℝ²` whose Lebesgue measure equals `MoserWorm.convexWormCoverConstant`.

The proof proceeds via:
1. Finiteness of `convexWormCoverConstant` from the radius-`1/2` disc cover.
2. Passing a minimizing sequence to closures (without changing area, since the frontier of a
   convex set has Haar measure zero) and aligning each cover by a rigid motion to contain an
   explicit L-shaped unit worm, yielding a uniform inner ball `closedBall 0 (1/20)`.
3. Deriving a uniform outer ball `closedBall 0 R₀` from convexity, the inner ball, and the
   uniform area bound.
4. A self-contained Blaschke-type diagonal extraction yielding a closed limit set `Klim`.
5. Verifying convexity, worm-cover membership (via compactness of planar rotations and bounded
   translations), and minimal area (via homothety `(1 + 20 ε) • K (φ k)`).
-/

open EuclideanGeometry MeasureTheory Set Metric Filter Topology

namespace MoserWormAttained

open MoserWorm

/-- Construct a point in `ℝ² = EuclideanSpace ℝ (Fin 2)` from its coordinates. -/
noncomputable def mkPt (x y : ℝ) : ℝ² :=
  WithLp.toLp 2 ![x, y]

@[simp]
lemma mkPt_apply_zero (x y : ℝ) : mkPt x y 0 = x := rfl

@[simp]
lemma mkPt_apply_one (x y : ℝ) : mkPt x y 1 = y := rfl

lemma norm_sq_eq_coords (p : ℝ²) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs]

lemma abs_coord_le_norm (p : ℝ²) (i : Fin 2) : |p i| ≤ ‖p‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i

/- ### Closure preserves convexity, worm-cover membership, and area -/

lemma volume_closure_eq_of_convex {X : Set ℝ²} (hX : Convex ℝ X) :
    volume (closure X) = volume X := by
  refine le_antisymm ?_ (measure_mono subset_closure)
  have hsub : closure X ⊆ X ∪ frontier X := by
    intro x hx
    by_cases hxX : x ∈ X
    · exact Or.inl hxX
    · exact Or.inr ⟨hx, fun h => hxX (interior_subset h)⟩
  calc
    volume (closure X) ≤ volume (X ∪ frontier X) := measure_mono hsub
    _ ≤ volume X + volume (frontier X) := measure_union_le X (frontier X)
    _ = volume X := by rw [hX.addHaar_frontier volume, add_zero]

lemma closure_mem_wormCovers {X : Set ℝ²} (hX : X ∈ WormCovers) :
    closure X ∈ WormCovers := by
  refine ⟨isClosed_closure.measurableSet, fun w hw => ?_⟩
  obtain ⟨e, v, hdet, hsub⟩ := hX.2 w hw
  exact ⟨e, v, hdet, hsub.trans (image_mono subset_closure)⟩

/- ### Rigid motions preserve convexity, worm-cover membership, and area -/

lemma rigid_image_convex {X : Set ℝ²} (hX : Convex ℝ X) (e : ℝ² ≃ₗᵢ[ℝ] ℝ²) (v : ℝ²) :
    Convex ℝ ((fun x => e x + v) '' X) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hX hx hy ha hb hab, ?_⟩
  simp only [map_add, map_smul, smul_add]
  abel_nf
  rw [← add_smul, hab, one_smul]

lemma rigid_image_mem_wormCovers {X : Set ℝ²} (hX : X ∈ WormCovers)
    (e : ℝ² ≃ₗᵢ[ℝ] ℝ²) (hdet : e.toLinearEquiv.det = 1) (v : ℝ²) :
    (fun x => e x + v) '' X ∈ WormCovers := by
  let h : ℝ² ≃ₜ ℝ² := e.toHomeomorph.trans (Homeomorph.addRight v)
  refine ⟨h.toMeasurableEquiv.measurableSet_image.mpr hX.1, fun w hw => ?_⟩
  obtain ⟨e', v', hdet', hsub⟩ := hX.2 w hw
  refine ⟨e.symm.trans e', v' - e' (e.symm v), ?_, ?_⟩
  · ext
    simp only [LinearEquiv.coe_det, Units.val_one]
    have hcomp : ((e.symm.trans e').toLinearEquiv : ℝ² →ₗ[ℝ] ℝ²) =
        (e'.toLinearEquiv : ℝ² →ₗ[ℝ] ℝ²).comp (e.toLinearEquiv.symm : ℝ² →ₗ[ℝ] ℝ²) := by
      ext x
      rfl
    have h1 : LinearMap.det (e'.toLinearEquiv : ℝ² →ₗ[ℝ] ℝ²) = 1 := by
      simpa [LinearEquiv.coe_det] using congrArg Units.val hdet'
    have h2 : LinearMap.det (e.toLinearEquiv.symm : ℝ² →ₗ[ℝ] ℝ²) = 1 := by
      have he : LinearMap.det (e.toLinearEquiv : ℝ² →ₗ[ℝ] ℝ²) = 1 := by
        simpa [LinearEquiv.coe_det] using congrArg Units.val hdet
      have hmul : LinearMap.det (e.toLinearEquiv : ℝ² →ₗ[ℝ] ℝ²) *
          LinearMap.det (e.toLinearEquiv.symm : ℝ² →ₗ[ℝ] ℝ²) = 1 := by
        rw [← LinearMap.det_comp]
        simp
      rw [he, one_mul] at hmul
      exact hmul
    rw [hcomp, LinearMap.det_comp, h1, h2, mul_one]
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := hsub hz
    refine ⟨e x + v, ⟨x, hx, rfl⟩, ?_⟩
    simp only [LinearIsometryEquiv.trans_apply, map_add, LinearIsometryEquiv.symm_apply_apply]
    abel

lemma rigid_image_volume (X : Set ℝ²) (e : ℝ² ≃ₗᵢ[ℝ] ℝ²) (hdet : e.toLinearEquiv.det = 1)
    (v : ℝ²) : volume ((fun x => e x + v) '' X) = volume X := by
  have himg : (fun x => e x + v) '' X = (· + v) '' (e.toLinearMap '' X) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [himg, image_add_right, measure_preimage_add_right, Measure.addHaar_image_linearMap]
  have hdet' : LinearMap.det e.toLinearMap = 1 := by
    simpa [LinearEquiv.coe_det] using congrArg Units.val hdet
  rw [hdet', abs_one, ENNReal.ofReal_one, one_mul]

/- ### The L-shaped worm and uniform inner ball -/

/-- An L-shaped unit-length curve from `(0, 0)` to `(1/2, 0)` to `(1/2, 1/2)`. -/
noncomputable def lWormFun (t : Set.Icc (0 : ℝ) 1) : ℝ² :=
  if t.1 ≤ 1 / 2 then mkPt t.1 0 else mkPt (1 / 2) (t.1 - 1 / 2)

lemma lWorm_mem_worms : Set.range lWormFun ∈ Worms := by
  refine ⟨lWormFun, ?_, rfl⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, Subtype.dist_eq]
  have hsq : ‖lWormFun s - lWormFun t‖ ^ 2 ≤ (s.1 - t.1) ^ 2 := by
    rw [norm_sq_eq_coords]
    simp only [PiLp.sub_apply, lWormFun]
    split_ifs with hs ht ht <;> simp only [mkPt_apply_zero, mkPt_apply_one] <;> nlinarith
  have hle : ‖lWormFun s - lWormFun t‖ ≤ |s.1 - t.1| := by
    rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs]
    exact hsq
  exact hle

lemma closedBall_subset_of_lWorm_subset {S : Set ℝ²} (hS : Convex ℝ S)
    (hl : Set.range lWormFun ⊆ S) :
    closedBall (mkPt (1 / 3) (1 / 6)) (1 / 20) ⊆ S := by
  have hp0 : mkPt 0 0 ∈ S := hl ⟨⟨0, by norm_num, by norm_num⟩, by simp [lWormFun]⟩
  have hp1 : mkPt (1 / 2) 0 ∈ S := hl ⟨⟨1 / 2, by norm_num, by norm_num⟩, by simp [lWormFun]⟩
  have hp2 : mkPt (1 / 2) (1 / 2) ∈ S := hl ⟨⟨1, by norm_num, by norm_num⟩, by
    simp [lWormFun]
    norm_num⟩
  intro x hx
  rw [mem_closedBall, dist_eq_norm] at hx
  have hx0 : |x 0 - 1 / 3| ≤ 1 / 20 := by
    simpa [PiLp.sub_apply, mkPt_apply_zero] using
      (abs_coord_le_norm (x - mkPt (1 / 3) (1 / 6)) 0).trans hx
  have hx1 : |x 1 - 1 / 6| ≤ 1 / 20 := by
    simpa [PiLp.sub_apply, mkPt_apply_one] using
      (abs_coord_le_norm (x - mkPt (1 / 3) (1 / 6)) 1).trans hx
  rw [abs_le] at hx0 hx1
  set w0 : ℝ := 1 - 2 * x 0
  set w1 : ℝ := 2 * (x 0 - x 1)
  set w2 : ℝ := 2 * x 1
  set s : ℝ := w1 + w2
  have hw0 : 0 ≤ w0 := by linarith
  have hw1 : 0 ≤ w1 := by linarith
  have hw2 : 0 ≤ w2 := by linarith
  have hs_pos : 0 < s := by linarith
  have hq : (w1 / s) • mkPt (1 / 2) 0 + (w2 / s) • mkPt (1 / 2) (1 / 2) ∈ S :=
    hS hp1 hp2 (div_nonneg hw1 hs_pos.le) (div_nonneg hw2 hs_pos.le) (by
      rw [← add_div, div_self hs_pos.ne'])
  have hcomb : w0 • mkPt 0 0 +
      s • ((w1 / s) • mkPt (1 / 2) 0 + (w2 / s) • mkPt (1 / 2) (1 / 2)) ∈ S :=
    hS hp0 hq hw0 hs_pos.le (by ring)
  have hvec : w0 • mkPt 0 0 +
      s • ((w1 / s) • mkPt (1 / 2) 0 + (w2 / s) • mkPt (1 / 2) (1 / 2)) =
      w0 • mkPt 0 0 + w1 • mkPt (1 / 2) 0 + w2 • mkPt (1 / 2) (1 / 2) := by
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne',
      add_assoc]
  rw [hvec] at hcomb
  convert hcomb using 1
  ext i
  fin_cases i <;> simp [w0, w1, w2] <;> ring

/- ### Uniform outer ball from inner ball and area bound -/

lemma subset_closedBall_of_innerBall_and_volume_le {K : Set ℝ²} {M : ENNReal}
    (hK : Convex ℝ K) (hball : closedBall (0 : ℝ²) (1 / 20) ⊆ K)
    (hvol : volume K ≤ M) (hM : M ≠ ⊤) :
    K ⊆ closedBall (0 : ℝ²) (M.toReal / (volume (closedBall (0 : ℝ²) (1 / 40))).toReal) := by
  set V0 : ENNReal := volume (closedBall (0 : ℝ²) (1 / 40))
  have hV0_pos : 0 < V0 := measure_closedBall_pos volume 0 (by norm_num)
  have hV0_lt_top : V0 < ⊤ := measure_closedBall_lt_top
  have hV0_toReal_pos : 0 < V0.toReal := ENNReal.toReal_pos hV0_pos.ne' hV0_lt_top.ne
  intro p hp
  rw [mem_closedBall, dist_zero_right]
  by_cases hp0 : p = 0
  · subst hp0
    simp only [norm_zero]
    exact div_nonneg ENNReal.toReal_nonneg hV0_toReal_pos.le
  set R : ℝ := ‖p‖
  have hR_pos : 0 < R := norm_pos_iff.mpr hp0
  set u : ℝ² := mkPt (-p 1 / R) (p 0 / R)
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [norm_sq_eq_coords]
      simp only [u, mkPt_apply_zero, mkPt_apply_one]
      have hp_sq : p 0 ^ 2 + p 1 ^ 2 = R ^ 2 := (norm_sq_eq_coords p).symm
      field_simp [hR_pos.ne']
      linarith
    nlinarith [norm_nonneg u]
  let L : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun v => v 0 • p + v 1 • u
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_smul]
        abel
      map_smul' := fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  have hdet : LinearMap.det L = R := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [← LinearMap.det_toMatrix b.toBasis L, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix b.toBasis b.toBasis L 0 0 = p 0 := by
      simp [LinearMap.toMatrix_apply, b, L]
    have h10 : LinearMap.toMatrix b.toBasis b.toBasis L 1 0 = p 1 := by
      simp [LinearMap.toMatrix_apply, b, L]
    have h01 : LinearMap.toMatrix b.toBasis b.toBasis L 0 1 = -p 1 / R := by
      simp [LinearMap.toMatrix_apply, b, L, u]
    have h11 : LinearMap.toMatrix b.toBasis b.toBasis L 1 1 = p 0 / R := by
      simp [LinearMap.toMatrix_apply, b, L, u]
    rw [h00, h10, h01, h11]
    have hp_sq : p 0 ^ 2 + p 1 ^ 2 = R ^ 2 := (norm_sq_eq_coords p).symm
    field_simp [hR_pos.ne']
    linarith
  have hsub : L '' closedBall (mkPt (1 / 4) 0) (1 / 40) ⊆ K := by
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_closedBall, dist_eq_norm] at hv
    have hv0 : |v 0 - 1 / 4| ≤ 1 / 40 := by
      simpa [PiLp.sub_apply, mkPt_apply_zero] using
        (abs_coord_le_norm (v - mkPt (1 / 4) 0) 0).trans hv
    have hv1 : |v 1| ≤ 1 / 40 := by
      simpa [PiLp.sub_apply, mkPt_apply_one] using
        (abs_coord_le_norm (v - mkPt (1 / 4) 0) 1).trans hv
    rw [abs_le] at hv0
    have ha0 : 0 ≤ v 0 := by linarith
    have ha1 : 1 / 2 ≤ 1 - v 0 := by linarith
    have h1a_pos : 0 < 1 - v 0 := by linarith
    set q : ℝ² := (v 1 / (1 - v 0)) • u
    have hq_mem : q ∈ K := by
      apply hball
      rw [mem_closedBall, dist_zero_right, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
        abs_div, abs_of_pos h1a_pos]
      rw [div_le_iff₀ h1a_pos]
      linarith
    have hcomb : v 0 • p + (1 - v 0) • q ∈ K :=
      hK hp hq_mem ha0 h1a_pos.le (by ring)
    have heq : v 0 • p + (1 - v 0) • q = L v := by
      simp only [q, L, LinearMap.coe_mk, AddHom.coe_mk, smul_smul]
      rw [mul_div_cancel₀ _ h1a_pos.ne']
    rwa [heq] at hcomb
  have hmeas : ENNReal.ofReal R * V0 ≤ M := by
    calc
      ENNReal.ofReal R * V0
          = ENNReal.ofReal |LinearMap.det L| * volume (closedBall (mkPt (1 / 4) 0) (1 / 40)) := by
            rw [hdet, abs_of_pos hR_pos, Measure.addHaar_closedBall_center]
      _ = volume (L '' closedBall (mkPt (1 / 4) 0) (1 / 40)) := by
            rw [Measure.addHaar_image_linearMap]
      _ ≤ volume K := measure_mono hsub
      _ ≤ M := hvol
  have hreal : R * V0.toReal ≤ M.toReal := by
    have h1 := ENNReal.toReal_mono hM hmeas
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR_pos.le] at h1
  exact (le_div_iff₀ hV0_toReal_pos).mpr hreal

/- ### Diagonal extraction and Blaschke-type compactness -/

/-- Given a countable family of finite-valued sequences `g m : ℕ → α m`, extract a strictly
increasing subsequence `φ` on which every `g m ∘ φ` is eventually constant. -/
lemma exists_strictMono_eventually_const {α : ℕ → Type*} [∀ m, Finite (α m)]
    (g : ∀ m, ℕ → α m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, ∀ k ≥ m + 1, g m (φ k) = g m (φ (m + 1)) := by
  have hstep : ∀ (m : ℕ) (f : ℕ → ℕ), StrictMono f →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j, g m (f (σ j)) = g m (f (σ 0)) := by
    intro m f _
    obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber (fun k => g m (f k))
    have ha' : ((fun k => g m (f k)) ⁻¹' {a}).Infinite := Set.infinite_coe_iff.mp ha
    refine ⟨Nat.nth (· ∈ (fun k => g m (f k)) ⁻¹' {a}), Nat.nth_strictMono ha', fun j => ?_⟩
    have hj : g m (f (Nat.nth (· ∈ (fun k => g m (f k)) ⁻¹' {a}) j)) = a :=
      Nat.nth_mem_of_infinite ha' j
    have h0 : g m (f (Nat.nth (· ∈ (fun k => g m (f k)) ⁻¹' {a}) 0)) = a :=
      Nat.nth_mem_of_infinite ha' 0
    rw [hj, h0]
  choose σ hσ_mono hσ_const using hstep
  let build : ℕ → { f : ℕ → ℕ // StrictMono f } :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev =>
      ⟨prev.1 ∘ σ m prev.1 prev.2, prev.2.comp (hσ_mono m prev.1 prev.2)⟩
  let φ : ℕ → ℕ := fun k => (build k).1 k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    change (build k).1 k < (build k).1 (σ k (build k).1 (build k).2 (k + 1))
    apply (build k).2
    have hle : k + 1 ≤ σ k (build k).1 (build k).2 (k + 1) :=
      (hσ_mono k (build k).1 (build k).2).id_le (k + 1)
    omega
  have hmem : ∀ m d j, ∃ i, (build (m + d)).1 j = (build m).1 i := by
    intro m d
    induction d with
    | zero => intro j; exact ⟨j, rfl⟩
    | succ d ih =>
      intro j
      exact ih (σ (m + d) (build (m + d)).1 (build (m + d)).2 j)
  refine ⟨φ, hφ_mono, fun m k hk => ?_⟩
  have hval : ∀ n ≥ m + 1, g m (φ n) = g m ((build (m + 1)).1 0) := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨i, hi⟩ := hmem (m + 1) d (m + 1 + d)
    change g m ((build (m + 1 + d)).1 (m + 1 + d)) = g m ((build (m + 1)).1 0)
    rw [hi]
    exact hσ_const m (build m).1 (build m).2 i
  rw [hval k hk, hval (m + 1) le_rfl]

/-- Compactness for a sequence of subsets of a closed ball `closedBall 0 R₀`: there is a strictly
increasing subsequence `φ` and a closed limit set `Klim` satisfying both the Kuratowski limsup
inclusion and uniform eventual containment inside every `ε`-neighborhood of `K (φ k)`. -/
lemma exists_subseq_limit_set {R₀ : ℝ} (K : ℕ → Set ℝ²)
    (hbound : ∀ n, K n ⊆ closedBall (0 : ℝ²) R₀) :
    ∃ (φ : ℕ → ℕ) (Klim : Set ℝ²), StrictMono φ ∧ IsClosed Klim ∧
      (∀ (ψ : ℕ → ℕ) (x : ℕ → ℝ²) (z : ℝ²), StrictMono ψ →
        (∀ j, x j ∈ K (φ (ψ j))) → Tendsto x atTop (𝓝 z) → z ∈ Klim) ∧
      (∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ x ∈ Klim, ∃ y ∈ K (φ k), dist x y < ε) := by
  classical
  let r : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hr_pos : ∀ m, 0 < r m := fun m => by positivity
  have hcov : ∀ m, ∃ F : Finset ℝ², closedBall (0 : ℝ²) R₀ ⊆ ⋃ z ∈ F, ball z (r m) := by
    intro m
    obtain ⟨t, ht_fin, ht_cov⟩ :=
      Metric.totallyBounded_iff.mp (isCompact_closedBall (0 : ℝ²) R₀).totallyBounded (r m) (hr_pos m)
    refine ⟨ht_fin.toFinset, ht_cov.trans ?_⟩
    intro x hx
    simp only [mem_iUnion, Set.Finite.mem_toFinset] at hx ⊢
    exact hx
  choose F hF using hcov
  let S : ∀ m, ℕ → { s : Finset ℝ² // s ⊆ F m } := fun m n =>
    ⟨(F m).filter (fun z => (K n ∩ closedBall z (r m)).Nonempty), Finset.filter_subset _ _⟩
  have hfin : ∀ m, Finite { s : Finset ℝ² // s ⊆ F m } := fun m =>
    Finite.of_injective (fun s => (⟨s.1, Finset.mem_powerset.mpr s.2⟩ : (F m).powerset))
      (fun a b h => Subtype.ext (congrArg (fun x : (F m).powerset => x.1) h))
  obtain ⟨φ, hφ_mono, hφ_const⟩ := exists_strictMono_eventually_const S
  let Slim : ℕ → Finset ℝ² := fun m => (S m (φ (m + 1))).1
  have hSlim_eq : ∀ m, ∀ k ≥ m + 1, (S m (φ k)).1 = Slim m := fun m k hk =>
    congrArg Subtype.val (hφ_const m k hk)
  let U : ℕ → Set ℝ² := fun m => ⋃ z ∈ (Slim m : Set ℝ²), closedBall z (r m)
  have hU_closed : ∀ m, IsClosed (U m) := fun m =>
    (Slim m).finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedBall
  let Klim : Set ℝ² := ⋂ m, U m
  refine ⟨φ, Klim, hφ_mono, isClosed_iInter hU_closed, ?_, ?_⟩
  · intro ψ x z hψ_mono hx hx_tendsto
    rw [mem_iInter]
    intro m
    refine (hU_closed m).mem_of_tendsto hx_tendsto ?_
    rw [eventually_atTop]
    refine ⟨m + 1, fun j hj => ?_⟩
    have hψj : m + 1 ≤ ψ j := hj.trans (hψ_mono.id_le j)
    have hxjB : x j ∈ closedBall (0 : ℝ²) R₀ := hbound (φ (ψ j)) (hx j)
    obtain ⟨c, hcF, hxc⟩ := by
      have hmem := hF m hxjB
      simpa only [mem_iUnion] using hmem
    have hc_mem : c ∈ Slim m := by
      rw [← hSlim_eq m (ψ j) hψj]
      simp only [S, Finset.mem_filter]
      exact ⟨hcF, x j, hx j, ball_subset_closedBall hxc⟩
    exact mem_biUnion (Finset.mem_coe.mpr hc_mem) (ball_subset_closedBall hxc)
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
    have h2r : 2 * r m < ε := by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hlt : 2 / ε < (m : ℝ) + 1 := hm.trans (lt_add_one _)
      have h1 : 2 < ((m : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hlt
      dsimp only [r]
      rw [mul_one_div, div_lt_iff₀ hm_pos]
      linarith
    refine ⟨m + 1, fun k hk x hx => ?_⟩
    have hxU : x ∈ U m := (mem_iInter.mp hx) m
    obtain ⟨c, hcS, hxc⟩ := by simpa only [U, mem_iUnion] using hxU
    have hcS' : c ∈ Slim m := Finset.mem_coe.mp hcS
    rw [← hSlim_eq m k hk] at hcS'
    simp only [S, Finset.mem_filter] at hcS'
    obtain ⟨y, hyK, hyc⟩ := hcS'.2
    refine ⟨y, hyK, ?_⟩
    have h1 : dist x c ≤ r m := mem_closedBall.mp hxc
    have h2 : dist y c ≤ r m := mem_closedBall.mp hyc
    calc
      dist x y ≤ dist x c + dist c y := dist_triangle x c y
      _ = dist x c + dist y c := by rw [dist_comm c y]
      _ ≤ r m + r m := add_le_add h1 h2
      _ = 2 * r m := by ring
      _ < ε := h2r

/- ### Properties of the limit set `Klim` -/

lemma limit_convex {K : ℕ → Set ℝ²} {φ : ℕ → ℕ} {Klim : Set ℝ²}
    (hK_conv : ∀ n, Convex ℝ (K n))
    (hKlim_limsup : ∀ (ψ : ℕ → ℕ) (x : ℕ → ℝ²) (z : ℝ²), StrictMono ψ →
      (∀ j, x j ∈ K (φ (ψ j))) → Tendsto x atTop (𝓝 z) → z ∈ Klim)
    (hKlim_nhd : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ x ∈ Klim, ∃ y ∈ K (φ k), dist x y < ε) :
    Convex ℝ Klim := by
  intro x hx y hy a b ha hb hab
  have hN : ∀ n : ℕ, ∃ N : ℕ, ∀ k ≥ N,
      ∀ z ∈ Klim, ∃ w ∈ K (φ k), dist z w < 1 / ((n : ℝ) + 1) :=
    fun n => hKlim_nhd (1 / ((n : ℝ) + 1)) (by positivity)
  choose N hN using hN
  let ψ : ℕ → ℕ := Nat.rec (N 0) fun n prev => max (prev + 1) (N (n + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hψ_ge : ∀ n, N n ≤ ψ n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hx_ex : ∀ n, ∃ u ∈ K (φ (ψ n)), dist x u < 1 / ((n : ℝ) + 1) :=
    fun n => hN n (ψ n) (hψ_ge n) x hx
  have hy_ex : ∀ n, ∃ v ∈ K (φ (ψ n)), dist y v < 1 / ((n : ℝ) + 1) :=
    fun n => hN n (ψ n) (hψ_ge n) y hy
  choose u hu_mem hu_dist using hx_ex
  choose v hv_mem hv_dist using hy_ex
  have htend_of_dist : ∀ (p : ℝ²) (s : ℕ → ℝ²),
      (∀ n, dist p (s n) < 1 / ((n : ℝ) + 1)) → Tendsto s atTop (𝓝 p) := by
    intro p s hs
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    refine ⟨M, fun n hn => ?_⟩
    rw [dist_comm]
    have h1 : 1 / ((n : ℝ) + 1) < ε := by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt : 1 / ε < (n : ℝ) + 1 :=
        hM.trans_le ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
      have hmul : 1 < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hlt
      rw [div_lt_iff₀ hn_pos]
      linarith
    exact (hs n).trans h1
  have hu_lim : Tendsto u atTop (𝓝 x) := htend_of_dist x u hu_dist
  have hv_lim : Tendsto v atTop (𝓝 y) := htend_of_dist y v hv_dist
  have hcomb_mem : ∀ n, a • u n + b • v n ∈ K (φ (ψ n)) :=
    fun n => hK_conv (φ (ψ n)) (hu_mem n) (hv_mem n) ha hb hab
  have hcomb_lim : Tendsto (fun n => a • u n + b • v n) atTop (𝓝 (a • x + b • y)) :=
    (tendsto_const_nhds.smul hu_lim).add (tendsto_const_nhds.smul hv_lim)
  exact hKlim_limsup ψ _ _ hψ_mono hcomb_mem hcomb_lim

lemma limit_mem_wormCovers {R₀ : ℝ} {K : ℕ → Set ℝ²} {φ : ℕ → ℕ} {Klim : Set ℝ²}
    (hK_cov : ∀ n, K n ∈ WormCovers)
    (hK_bound : ∀ n, K n ⊆ closedBall (0 : ℝ²) R₀)
    (hKlim_closed : IsClosed Klim)
    (hKlim_limsup : ∀ (ψ : ℕ → ℕ) (x : ℕ → ℝ²) (z : ℝ²), StrictMono ψ →
      (∀ j, x j ∈ K (φ (ψ j))) → Tendsto x atTop (𝓝 z) → z ∈ Klim) :
    Klim ∈ WormCovers := by
  refine ⟨hKlim_closed.measurableSet, ?_⟩
  rintro w ⟨f, hf, rfl⟩
  let o : Orientation ℝ ℝ² (Fin 2) := positiveOrientation
  let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  have hcover_k : ∀ k : ℕ, ∃ (t : ℝ) (v : ℝ²), t ∈ Set.Icc (-Real.pi) Real.pi ∧
      v ∈ closedBall (0 : ℝ²) (‖f t0‖ + R₀) ∧
      Set.range f ⊆ (fun x => o.rotation (t : Real.Angle) x + v) '' K (φ k) := by
    intro k
    obtain ⟨e, v, hdet, hsub⟩ := (hK_cov (φ k)).2 _ ⟨f, hf, rfl⟩
    have hdet_pos : 0 < LinearMap.det (e.toLinearEquiv : ℝ² →ₗ[ℝ] ℝ²) := by
      have h1 : LinearMap.det (e.toLinearEquiv : ℝ² →ₗ[ℝ] ℝ²) = 1 := by
        simpa [LinearEquiv.coe_det] using congrArg Units.val hdet
      linarith
    obtain ⟨θ, rfl⟩ := o.exists_linearIsometryEquiv_eq_of_det_pos hdet_pos
    refine ⟨θ.toReal, v, ⟨(Real.Angle.neg_pi_lt_toReal θ).le, Real.Angle.toReal_le_pi θ⟩, ?_, ?_⟩
    · have hf0 : f t0 ∈ (fun x => o.rotation θ x + v) '' K (φ k) := hsub ⟨t0, rfl⟩
      obtain ⟨x0, hx0K, hx0eq⟩ := hf0
      dsimp only at hx0eq
      have hv_eq : v = f t0 - o.rotation θ x0 := by
        rw [← hx0eq]
        abel
      rw [mem_closedBall, dist_zero_right, hv_eq]
      calc
        ‖f t0 - o.rotation θ x0‖
            ≤ ‖f t0‖ + ‖o.rotation θ x0‖ := norm_sub_le _ _
        _ = ‖f t0‖ + ‖x0‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ ‖f t0‖ + R₀ := by
            gcongr
            simpa [mem_closedBall, dist_zero_right] using hK_bound (φ k) hx0K
    · simpa [Real.Angle.coe_toReal] using hsub
  choose t v ht_mem hv_mem hsub_k using hcover_k
  have hcomp : IsCompact (Set.Icc (-Real.pi) Real.pi ×ˢ closedBall (0 : ℝ²) (‖f t0‖ + R₀)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨⟨t₀, v₀⟩, _, ψ, hψ_mono, hψ_lim⟩ :=
    hcomp.tendsto_subseq (x := fun k => (t k, v k)) (fun k => ⟨ht_mem k, hv_mem k⟩)
  have ht_lim : Tendsto (fun j => t (ψ j)) atTop (𝓝 t₀) :=
    (continuous_fst.tendsto _).comp hψ_lim
  have hv_lim : Tendsto (fun j => v (ψ j)) atTop (𝓝 v₀) :=
    (continuous_snd.tendsto _).comp hψ_lim
  refine ⟨o.rotation (t₀ : Real.Angle), v₀, o.linearEquiv_det_rotation _, ?_⟩
  intro y hy
  have hx_mem : ∀ j, (o.rotation (t (ψ j) : Real.Angle)).symm (y - v (ψ j)) ∈ K (φ (ψ j)) := by
    intro j
    obtain ⟨x, hxK, rfl⟩ := hsub_k (ψ j) hy
    simpa using hxK
  have hx_lim : Tendsto (fun j => (o.rotation (t (ψ j) : Real.Angle)).symm (y - v (ψ j)))
      atTop (𝓝 ((o.rotation (t₀ : Real.Angle)).symm (y - v₀))) := by
    have hform : ∀ (s : ℝ) (w : ℝ²), (o.rotation (s : Real.Angle)).symm w =
        Real.cos s • w - Real.sin s • o.rightAngleRotation w := by
      intro s w
      rw [o.rotation_symm_apply, Real.Angle.cos_coe, Real.Angle.sin_coe]
    simp_rw [hform]
    have hy_lim : Tendsto (fun j => y - v (ψ j)) atTop (𝓝 (y - v₀)) :=
      tendsto_const_nhds.sub hv_lim
    exact ((Real.continuous_cos.tendsto _ |>.comp ht_lim).smul hy_lim).sub
      ((Real.continuous_sin.tendsto _ |>.comp ht_lim).smul
        ((o.rightAngleRotation.continuous.tendsto _).comp hy_lim))
  have hlim_in : (o.rotation (t₀ : Real.Angle)).symm (y - v₀) ∈ Klim :=
    hKlim_limsup ψ _ _ hψ_mono hx_mem hx_lim
  exact ⟨(o.rotation (t₀ : Real.Angle)).symm (y - v₀), hlim_in, by simp⟩

open scoped Pointwise in
lemma limit_volume_le {c : ENNReal} (hc_ne_top : c ≠ ⊤)
    {K : ℕ → Set ℝ²} {φ : ℕ → ℕ} {Klim : Set ℝ²}
    (hφ_mono : StrictMono φ)
    (hK_conv : ∀ n, Convex ℝ (K n))
    (hK_inner : ∀ n, closedBall (0 : ℝ²) (1 / 20) ⊆ K n)
    (hK_vol : ∀ n, volume (K n) ≤ c + ENNReal.ofReal (1 / ((n : ℝ) + 1)))
    (hKlim_nhd : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ x ∈ Klim, ∃ y ∈ K (φ k), dist x y < ε) :
    volume Klim ≤ c := by
  have hstep_eps : ∀ ε > 0, volume Klim ≤ ENNReal.ofReal ((1 + 20 * ε) ^ 2) * c := by
    intro ε hε
    obtain ⟨N, hN⟩ := hKlim_nhd ε hε
    set lam : ℝ := 1 + 20 * ε
    have hlam_pos : 0 < lam := by positivity
    have hbound_k : ∀ k ≥ N,
        volume Klim ≤ ENNReal.ofReal (lam ^ 2) * (c + ENNReal.ofReal (1 / ((k : ℝ) + 1))) := by
      intro k hk
      have hsub : Klim ⊆ lam • K (φ k) := by
        intro x hx
        obtain ⟨y, hyK, hxy⟩ := hN k hk x hx
        set u : ℝ² := (1 / (20 * ε)) • (x - y)
        have huK : u ∈ K (φ k) := by
          apply hK_inner (φ k)
          rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by positivity : (0 : ℝ) < 1 / (20 * ε))]
          rw [dist_eq_norm] at hxy
          calc
            1 / (20 * ε) * ‖x - y‖ ≤ 1 / (20 * ε) * ε :=
              mul_le_mul_of_nonneg_left hxy.le (by positivity)
            _ = 1 / 20 := by field_simp [hε.ne']
        have hzK : (1 / lam) • y + (20 * ε / lam) • u ∈ K (φ k) :=
          hK_conv (φ k) hyK huK (by positivity) (by positivity) (by
            rw [← add_div, div_self hlam_pos.ne'])
        refine ⟨(1 / lam) • y + (20 * ε / lam) • u, hzK, ?_⟩
        dsimp only
        rw [smul_add, smul_smul, smul_smul]
        have h1 : lam * (1 / lam) = 1 := by field_simp [hlam_pos.ne']
        have h2 : lam * (20 * ε / lam) = 20 * ε := by field_simp [hlam_pos.ne']
        rw [h1, one_smul, h2]
        dsimp only [u]
        rw [smul_smul]
        have h3 : (20 * ε) * (1 / (20 * ε)) = 1 := by field_simp [hε.ne']
        rw [h3, one_smul]
        abel
      have hvol_lam : volume (lam • K (φ k)) = ENNReal.ofReal (lam ^ 2) * volume (K (φ k)) := by
        rw [Measure.addHaar_smul_of_nonneg volume hlam_pos.le, finrank_euclideanSpace_fin]
      have hdiv : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (add_le_add (Nat.cast_le.mpr (hφ_mono.id_le k)) le_rfl)
      have hvol_le : volume (K (φ k)) ≤ c + ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
        (hK_vol (φ k)).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hdiv))
      calc
        volume Klim ≤ volume (lam • K (φ k)) := measure_mono hsub
        _ = ENNReal.ofReal (lam ^ 2) * volume (K (φ k)) := hvol_lam
        _ ≤ ENNReal.ofReal (lam ^ 2) * (c + ENNReal.ofReal (1 / ((k : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hvol_le zero_le
    have htend : Tendsto
        (fun k : ℕ => ENNReal.ofReal (lam ^ 2) * (c + ENNReal.ofReal (1 / ((k : ℝ) + 1))))
        atTop (𝓝 (ENNReal.ofReal (lam ^ 2) * c)) := by
      have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp h0
      have h2 : Tendsto (fun k : ℕ => c + ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 c) := by
        simpa using tendsto_const_nhds.add h1
      exact ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨N, hbound_k⟩)
  have htend2 : Tendsto
      (fun n : ℕ => ENNReal.ofReal ((1 + 20 * (1 / ((n : ℝ) + 1))) ^ 2) * c)
      atTop (𝓝 c) := by
    have h0 : Tendsto (fun n : ℕ => (1 + 20 * (1 / ((n : ℝ) + 1))) ^ 2) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hlin : Tendsto (fun n : ℕ => (1 : ℝ) + 20 * (1 / ((n : ℝ) + 1)))
          atTop (𝓝 (1 + 20 * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
      simpa using hlin.pow 2
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 + 20 * (1 / ((n : ℝ) + 1))) ^ 2))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.ofReal_one] using
        (ENNReal.continuous_ofReal.tendsto 1).comp h0
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hc_ne_top)
  exact ge_of_tendsto htend2
    (Eventually.of_forall fun n => hstep_eps (1 / ((n : ℝ) + 1)) (by positivity))

end MoserWormAttained

open MoserWorm MoserWormAttained in
public theorem MoserWormAttained.bound_attained :
    ∃ X ∈ MoserWorm.WormCovers, Convex ℝ X ∧ volume X = MoserWorm.convexWormCoverConstant := by
  set c : ENNReal := convexWormCoverConstant
  have hc_le_disc : c ≤ volume (closedBall (0 : ℝ²) 0.5) :=
    csInf_le (OrderBot.bddBelow _) ⟨closedBall (0 : ℝ²) 0.5, disc_mem_worm_covers,
      convex_closedBall (0 : ℝ²) 0.5, rfl⟩
  have hc_ne_top : c ≠ ⊤ := (hc_le_disc.trans_lt measure_closedBall_lt_top).ne
  have hmin : ∀ n : ℕ, ∃ X ∈ WormCovers, Convex ℝ X ∧
      volume X < c + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have hpos : (0 : ENNReal) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hlt : c < c + ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      ENNReal.lt_add_right hc_ne_top hpos.ne'
    obtain ⟨v, ⟨X, hXcov, hXconv, rfl⟩, hv⟩ := sInf_lt_iff.mp hlt
    exact ⟨X, hXcov, hXconv, hv⟩
  choose X₀ hX₀_cov hX₀_conv hX₀_vol using hmin
  let q₀ : ℝ² := mkPt (1 / 3) (1 / 6)
  have halign : ∀ n : ℕ, ∃ (e : ℝ² ≃ₗᵢ[ℝ] ℝ²) (v : ℝ²),
      e.toLinearEquiv.det = 1 ∧ Set.range lWormFun ⊆ (fun x => e x + v) '' closure (X₀ n) :=
    fun n => (closure_mem_wormCovers (hX₀_cov n)).2 _ lWorm_mem_worms
  choose eₙ vₙ heₙ_det halign_sub using halign
  let K : ℕ → Set ℝ² := fun n => (fun x => eₙ n x + (vₙ n - q₀)) '' closure (X₀ n)
  have hK_cov : ∀ n, K n ∈ WormCovers := fun n =>
    rigid_image_mem_wormCovers (closure_mem_wormCovers (hX₀_cov n)) (eₙ n) (heₙ_det n) (vₙ n - q₀)
  have hK_conv : ∀ n, Convex ℝ (K n) := fun n =>
    rigid_image_convex (hX₀_conv n).closure (eₙ n) (vₙ n - q₀)
  have hK_vol : ∀ n, volume (K n) ≤ c + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n => by
    rw [rigid_image_volume _ (eₙ n) (heₙ_det n) (vₙ n - q₀),
      volume_closure_eq_of_convex (hX₀_conv n)]
    exact (hX₀_vol n).le
  have hK_inner : ∀ n, closedBall (0 : ℝ²) (1 / 20) ⊆ K n := by
    intro n z hz
    have hzq : z + q₀ ∈ closedBall q₀ (1 / 20) := by
      simpa [mem_closedBall, dist_eq_norm] using hz
    have hS_conv : Convex ℝ ((fun x => eₙ n x + vₙ n) '' closure (X₀ n)) :=
      rigid_image_convex (hX₀_conv n).closure (eₙ n) (vₙ n)
    obtain ⟨x, hx, hxe⟩ := closedBall_subset_of_lWorm_subset hS_conv (halign_sub n) hzq
    dsimp only at hxe
    refine ⟨x, hx, ?_⟩
    calc
      eₙ n x + (vₙ n - q₀) = (eₙ n x + vₙ n) - q₀ := by abel
      _ = (z + q₀) - q₀ := by rw [hxe]
      _ = z := by abel
  have hK_vol_le : ∀ n, volume (K n) ≤ c + 1 := fun n => by
    refine (hK_vol n).trans (add_le_add le_rfl ?_)
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hc1_ne_top : c + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hc_ne_top, ENNReal.one_ne_top⟩
  set R₀ : ℝ := (c + 1).toReal / (volume (closedBall (0 : ℝ²) (1 / 40))).toReal
  have hK_bound : ∀ n, K n ⊆ closedBall (0 : ℝ²) R₀ := fun n =>
    subset_closedBall_of_innerBall_and_volume_le (hK_conv n) (hK_inner n) (hK_vol_le n) hc1_ne_top
  obtain ⟨φ, Klim, hφ_mono, hKlim_closed, hKlim_limsup, hKlim_nhd⟩ :=
    exists_subseq_limit_set K hK_bound
  have hKlim_conv : Convex ℝ Klim := limit_convex hK_conv hKlim_limsup hKlim_nhd
  have hKlim_cov : Klim ∈ WormCovers := limit_mem_wormCovers hK_cov hK_bound hKlim_closed hKlim_limsup
  refine ⟨Klim, hKlim_cov, hKlim_conv, le_antisymm ?_ ?_⟩
  · exact limit_volume_le hc_ne_top hφ_mono hK_conv hK_inner hK_vol hKlim_nhd
  · exact csInf_le (OrderBot.bddBelow _) ⟨Klim, hKlim_cov, hKlim_conv, rfl⟩
