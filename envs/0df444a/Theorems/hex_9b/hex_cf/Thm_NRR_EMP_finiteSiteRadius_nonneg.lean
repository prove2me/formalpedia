-- Prove2me | Theorems.hex_9b.hex_cf.Thm_NRR_EMP_finiteSiteRadius_nonneg
-- name    : NRR.EMP.finiteSiteRadius_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:48:40.291672+00:00
-- url     : https://prove2.me/theorems/9bcf10af-912c-5b62-b7da-be94631e8e6c
-- title:
--   EMP: finite Site Radius nonneg
-- statement:
--   The EMP construction uses the finite Site Radius nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightOutward.lean#L37-L39
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightOutward.lean#L37-L39

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_74.hex_49.Def_NRR_EMP_EqualAreaWeightOutward
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR NRR.Geometry MeasureTheory
open NRR
open NRR.EMP
variable {n : Nat}

theorem NRR.EMP.finiteSiteRadius_nonneg (s : Fin n → Plane) :
    0 ≤ finiteSiteRadius s := by sorry
