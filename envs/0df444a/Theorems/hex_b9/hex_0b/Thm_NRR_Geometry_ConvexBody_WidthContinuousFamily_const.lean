-- Prove2me | Theorems.hex_b9.hex_0b.Thm_NRR_Geometry_ConvexBody_WidthContinuousFamily_const
-- name    : NRR.Geometry.ConvexBody.WidthContinuousFamily.const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:45:28.405686+00:00
-- url     : https://prove2.me/theorems/b90b9264-1fa5-423e-a60b-4092386d0bcb
-- title:
--   Width Continuous Family: const
-- statement:
--   **Constant family.** A constant family is a width continuous family.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthFamilies.lean#L84-L86
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthFamilies.lean#L84-L86

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Theorems.hex_89.hex_44.Thm_NRR_Geometry_ConvexBody_SupportFunctionContinuousFamily_const

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} [TopologicalSpace α]

theorem NRR.Geometry.ConvexBody.WidthContinuousFamily.const (K : ConvexBody E) :
    WidthContinuousFamily (fun _ : α => K) := by sorry
