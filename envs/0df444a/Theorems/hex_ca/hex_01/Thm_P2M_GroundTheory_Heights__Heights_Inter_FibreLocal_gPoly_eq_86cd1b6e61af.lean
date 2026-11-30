-- Prove2me | Theorems.hex_ca.hex_01.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_gPoly_eq_86cd1b6e61af
-- name    : P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_gPoly_eq_86cd1b6e61af
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:29:11.200677+00:00
-- url     : https://prove2.me/theorems/ca013e85-0da5-527f-be60-e06bb6c3b512
-- title:
--   P2 M Ground Theory Heights  Heights Inter Fibre Local g Poly eq 86cd1b6e61af: P2 M Ground Theory Heights  Heights Inter Fibre Local g Poly eq 86cd1b6e61af
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Fibre Local g Poly eq 86cd1b6e61af construction uses the P2 M Ground Theory Heights  Heights Inter Fibre Local g Poly eq 86cd1b6e61af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreLocal.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreLocal.lean#L32-L37

import Mathlib
import Definitions.hex_f9.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaA
import Definitions.hex_eb.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaB
import Definitions.hex_c5.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Assembly
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_48.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFibreLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.FibreLocal

theorem P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_gPoly_eq_86cd1b6e61af (k : ℕ) : gPoly k = FlagBundles.gKernel ℝ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«FibreLocal».«gPoly_eq» := P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_gPoly_eq_86cd1b6e61af
