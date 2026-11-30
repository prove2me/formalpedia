-- Prove2me | Theorems.hex_83.hex_91.Thm_SphereOddDegree_SphereDegreeSetup_degree_homotopy
-- name    : SphereOddDegree.SphereDegreeSetup.degree_homotopy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:59:52.381642+00:00
-- url     : https://prove2.me/theorems/83919513-87a1-5f69-8ab6-fc78cddba645
-- title:
--   Sphere Degree Setup: degree homotopy
-- statement:
--   **Homotopy invariance — unconditional given the setup.** Homotopic self-maps of
--   `Sphere n` (`n ≥ 1`) have equal degree. Unlike the conditional API, no separate
--   prism hypothesis is needed: the prism is part of `S`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L77-L80
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L77-L80

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)

theorem SphereOddDegree.SphereDegreeSetup.degree_homotopy {n : ℕ} (hn : 1 ≤ n)
    {f g : C(Sphere n, Sphere n)} (h : ContinuousMap.Homotopic f g) :
    S.degree hn f = S.degree hn g := by sorry
