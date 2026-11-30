-- Prove2me | Theorems.hex_c8.hex_3f.Thm_NRR_Geometry_ConvexBody_widthFunction_continuous_family_eval
-- name    : NRR.Geometry.ConvexBody.widthFunction_continuous_family_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:25:53.602072+00:00
-- url     : https://prove2.me/theorems/c83f14b9-3d3d-51eb-8784-0a1adc7a20a1
-- title:
--   Convex Body: width Function continuous family eval
-- statement:
--   **Evaluation.** Unfolding the predicate: joint continuity of `(t, u) ↦ w_{K_t}(u)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthFamilies.lean#L67-L70
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthFamilies.lean#L67-L70

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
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

theorem NRR.Geometry.ConvexBody.widthFunction_continuous_family_eval
    {K : α → ConvexBody E} (hK : WidthContinuousFamily K) :
    Continuous fun p : α × E => widthFunction (K p.1) p.2 := by sorry
