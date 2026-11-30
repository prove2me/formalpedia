-- Prove2me | Theorems.hex_9b.hex_f2.Thm_NRR_EMP_norm_site_le_finiteSiteRadius
-- name    : NRR.EMP.norm_site_le_finiteSiteRadius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:48:20.746133+00:00
-- url     : https://prove2.me/theorems/9bf22ce3-14bc-5335-8c3c-6f1e44218305
-- title:
--   EMP: norm site le finite Site Radius
-- statement:
--   The EMP construction uses the norm site le finite Site Radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightOutward.lean#L41-L44
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightOutward.lean#L41-L44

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

theorem NRR.EMP.norm_site_le_finiteSiteRadius (s : Fin n → Plane) (i : Fin n) :
    ‖s i‖ ≤ finiteSiteRadius s := by sorry
