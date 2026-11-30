-- Prove2me | Theorems.hex_cb.hex_0b.Thm_SphereOddDegree_SphereDegreeSetup_not_homotopic_of_degree_ne
-- name    : SphereOddDegree.SphereDegreeSetup.not_homotopic_of_degree_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:55:55.582218+00:00
-- url     : https://prove2.me/theorems/cb0be6f5-5189-5d96-bc2e-20fd86fe2931
-- title:
--   Sphere Degree Setup: not homotopic of degree ne
-- statement:
--   **Homotopy-class invariant.** Self-maps of different degree are not homotopic.
--   No separate prism hypothesis — it is part of `S`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L84-L87
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L84-L87

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_8b.hex_7e.Thm_SphereOddDegree_SphereOrientation_not_homotopic_of_degree_ne

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)

theorem SphereOddDegree.SphereDegreeSetup.not_homotopic_of_degree_ne {n : ℕ} (hn : 1 ≤ n)
    {f g : C(Sphere n, Sphere n)} (h : S.degree hn f ≠ S.degree hn g) :
    ¬ ContinuousMap.Homotopic f g := by sorry
