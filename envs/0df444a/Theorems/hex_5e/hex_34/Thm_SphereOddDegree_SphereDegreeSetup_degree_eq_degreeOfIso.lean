-- Prove2me | Theorems.hex_5e.hex_34.Thm_SphereOddDegree_SphereDegreeSetup_degree_eq_degreeOfIso
-- name    : SphereOddDegree.SphereDegreeSetup.degree_eq_degreeOfIso
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:06.830127+00:00
-- url     : https://prove2.me/theorems/5e3464bc-5b04-5e76-b4f0-69dfadf738ac
-- title:
--   Sphere Degree Setup: degree eq degree Of Iso
-- statement:
--   **Compatibility with the conditional API.** The setup degree is the conditional
--   `degreeOfIso` of `Degree.lean` at the setup's chosen identification.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L53-L54
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L53-L54

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)

theorem SphereOddDegree.SphereDegreeSetup.degree_eq_degreeOfIso {n : ℕ} (hn : 1 ≤ n) (f : C(Sphere n, Sphere n)) :
    S.degree hn f = degreeOfIso (S.orientation.iso n hn) f := by sorry
