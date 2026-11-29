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
public import MoserWormAttained.Proof

@[expose] public section

open EuclideanGeometry MeasureTheory

namespace MoserWorm

/--
The minimal area of a convex shape that can cover every unit-length curve is attained.
-/
theorem convex_mosers_worm_problem_bound_attained :
    ∃ X ∈ WormCovers, Convex ℝ X ∧ volume X = convexWormCoverConstant :=
  MoserWormAttained.bound_attained

end MoserWorm
