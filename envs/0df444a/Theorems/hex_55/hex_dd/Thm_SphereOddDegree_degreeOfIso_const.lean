-- Prove2me | Theorems.hex_55.hex_dd.Thm_SphereOddDegree_degreeOfIso_const
-- name    : SphereOddDegree.degreeOfIso_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:32:11.517255+00:00
-- url     : https://prove2.me/theorems/55dd7ab7-69ac-416d-915f-6acdff28f5ba
-- title:
--   Sphere Odd Degree: degree Of Iso const
-- statement:
--   **Degree of a one-point map is `0`** for `n ≥ 1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L107-L110
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L107-L110

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreeOfIso_const {n : ℕ} (e : SphereTopHomologyIso n) (hn : n ≠ 0)
    (c : Sphere n) :
    degreeOfIso e (ContinuousMap.const (Sphere n) c) = 0 := by sorry
