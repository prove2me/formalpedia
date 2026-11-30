-- Prove2me | Theorems.hex_67.hex_2c.Thm_NRR_EMP_powerDiagram_equalArea_weights_unique_core
-- name    : NRR.EMP.powerDiagram_equalArea_weights_unique_core
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:27:12.191647+00:00
-- url     : https://prove2.me/theorems/672cf12c-24f7-56e0-8f1a-8791c454ac20
-- title:
--   EMP: power Diagram equal Area weights unique core
-- statement:
--   Two equal-area weight vectors differ by a global additive constant.  No positivity
--   hypothesis on `n` is needed: the statement is vacuous when `n = 0`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightsUniqueness.lean#L34-L49
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightsUniqueness.lean#L34-L49

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_55.hex_cf.Def_NRR_EMP_EqualAreaWeightCellRigidity
import Definitions.hex_de.hex_91.Def_NRR_EMP_EqualAreaWeightMaxUnion
import Definitions.hex_c0.hex_1b.Def_NRR_EMP_EqualAreaWeightsUniqueness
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

theorem NRR.EMP.powerDiagram_equalArea_weights_unique_core
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hs : Function.Injective s)
    {w w' : Fin n → ℝ}
    (hw : EMP.IsEqualAreaWeight K s w)
    (hw' : EMP.IsEqualAreaWeight K s w') :
    ∃ c : ℝ, ∀ i, w' i = w i + c := by sorry
