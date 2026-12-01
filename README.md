# Attainment of Minimal Area in Moser's Convex Worm Problem in Lean 4

Standalone Lean 4 (`v4.35.0-rc2`) formalization proving that the infimal area of a convex universal cover for unit-length curves in $\mathbb{R}^2$ is attained by a convex measurable worm cover, matching `MoserWorm.convex_mosers_worm_problem_bound_attained` from `google-deepmind/formal-conjectures`.

## Proof Overview

1. **Closure & finiteness:** The radius-$1/2$ disc is a convex worm cover of finite area, giving `convexWormCoverConstant < ⊤`. Taking closures of a minimizing sequence preserves convexity, worm-cover membership, and Lebesgue measure (`Convex.addHaar_frontier`).
2. **Uniform inner and outer balls:** Aligning each closed convex cover by an orientation-preserving rigid motion to contain an explicit unit L-shaped curve $(0,0) \to (1/2,0) \to (1/2,1/2)$ gives a uniform inner ball $\overline{B}(0, 1/20)$ by convexity. Combining the inner ball with the uniform area bound gives a uniform outer ball $\overline{B}(0, R_0)$.
3. **Self-contained Blaschke selection:** Diagonal extraction over finite $1/(m+1)$-nets of $\overline{B}(0, R_0)$ extracts a subsequence with closed limit set $K_{\lim}$ satisfying both the Kuratowski limsup closure property and uniform eventual $\varepsilon$-neighborhood containment.
4. **Minimality:** $K_{\lim}$ is convex, covers every worm (by compactness of $SO(2)$ and bounded translations), and satisfies $K_{\lim} \subseteq (1 + 20\varepsilon) K_{\varphi(k)}$ for large $k$, whence $\mathrm{volume}(K_{\lim}) \le (1 + 20\varepsilon)^2 \mathrm{volume}(K_{\varphi(k)}) \to c$, giving $\mathrm{volume}(K_{\lim}) = \mathrm{convexWormCoverConstant}$.

## References

- Moser's worm problem ([Wikipedia](https://en.wikipedia.org/wiki/Moser%27s_worm_problem); Tao's optimization constant 13a).
- Statement source: `google-deepmind/formal-conjectures`, `FormalConjectures/Wikipedia/MoserWorm.lean`.

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`AI-assisted Lean 4 formalization (gemini-4-neon)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
