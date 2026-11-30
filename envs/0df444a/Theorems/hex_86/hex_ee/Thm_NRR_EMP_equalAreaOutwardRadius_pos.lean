-- Prove2me | Theorems.hex_86.hex_ee.Thm_NRR_EMP_equalAreaOutwardRadius_pos
-- name    : NRR.EMP.equalAreaOutwardRadius_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:52.90971+00:00
-- url     : https://prove2.me/theorems/86ee06da-a3d8-5cd9-808a-8b6e00ead0a8
-- title:
--   EMP: equal Area Outward Radius pos
-- statement:
--   The EMP construction uses the equal Area Outward Radius pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCoercivity.lean#L370-L381
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCoercivity.lean#L370-L381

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
open Geometry RealInnerProductSpace
variable {n : Nat}

theorem NRR.EMP.equalAreaOutwardRadius_pos
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) :
    0 < equalAreaOutwardRadius K s hn := by sorry
