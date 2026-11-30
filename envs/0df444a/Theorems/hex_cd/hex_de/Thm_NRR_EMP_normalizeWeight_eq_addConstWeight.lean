-- Prove2me | Theorems.hex_cd.hex_de.Thm_NRR_EMP_normalizeWeight_eq_addConstWeight
-- name    : NRR.EMP.normalizeWeight_eq_addConstWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:24:25.726739+00:00
-- url     : https://prove2.me/theorems/cdde83a8-9134-53b1-8d8d-62c004dc8566
-- title:
--   EMP: normalize Weight eq add Const Weight
-- statement:
--   `normalizeWeight w` is the constant shift of `w` by `-(weightMean w)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedWeights.lean#L61-L65
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedWeights.lean#L61-L65

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_ea.hex_ea.Def_NRR_EMP_WeightShift
import Definitions.hex_38.hex_40.Def_NRR_EMP_EqualAreaWeightsExistence
import Definitions.hex_d9.hex_19.Def_NRR_EMP_NormalizedWeights
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.normalizeWeight_eq_addConstWeight (w : Fin n → ℝ) :
    normalizeWeight w = EMP.addConstWeight w (-(EMP.weightMean w)) := by sorry
