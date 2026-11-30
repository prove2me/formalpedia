-- Prove2me | Theorems.hex_72.hex_51.Thm_NRR_EMP_weightCoercivityGauge_smul
-- name    : NRR.EMP.weightCoercivityGauge_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:19.813453+00:00
-- url     : https://prove2.me/theorems/725152d9-9163-54dd-af03-40731768fe43
-- title:
--   EMP: weight Coercivity Gauge smul
-- statement:
--   The EMP construction uses the weight Coercivity Gauge smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCoercivity.lean#L109-L132
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCoercivity.lean#L109-L132

import Mathlib
import Definitions.hex_74.hex_49.Def_NRR_EMP_EqualAreaWeightOutward
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
import Definitions.hex_69.hex_ed.Def_NRR_EMP_EqualAreaWeightCoercivity
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
noncomputable section
open NRR Geometry RealInnerProductSpace
open NRR
open NRR.EMP
variable {n : Nat}

theorem NRR.EMP.weightCoercivityGauge_smul
    (hn : 0 < n) {r : Real} (hr : 0 ≤ r) (w : Fin n → Real) :
    weightCoercivityGauge (fun i => r * w i) = r * weightCoercivityGauge w := by sorry
