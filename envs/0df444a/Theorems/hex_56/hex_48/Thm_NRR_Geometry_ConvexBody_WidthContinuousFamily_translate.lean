-- Prove2me | Theorems.hex_56.hex_48.Thm_NRR_Geometry_ConvexBody_WidthContinuousFamily_translate
-- name    : NRR.Geometry.ConvexBody.WidthContinuousFamily.translate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:58:53.967003+00:00
-- url     : https://prove2.me/theorems/56486079-cc9c-5344-b644-767dfca013dc
-- title:
--   Width Continuous Family: translate
-- statement:
--   **Translated family.** Translating a continuous family by a continuous vector field keeps it a
--   width continuous family. Since width is translation invariant, the translated family is the same
--   function of `(t, u)` as the original; the continuity hypothesis `ha` on the vector field is not
--   needed but is included for a uniform interface.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthFamilies.lean#L92-L97
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthFamilies.lean#L92-L97

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Theorems.hex_c8.hex_e4.Thm_NRR_Geometry_ConvexBody_SupportFunctionContinuousFamily_translate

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

theorem NRR.Geometry.ConvexBody.WidthContinuousFamily.translate
    {K : α → ConvexBody E} (hK : WidthContinuousFamily K)
    (a : α → E) (ha : Continuous a) :
    WidthContinuousFamily (fun t => (K t).translate (a t)) := by sorry
