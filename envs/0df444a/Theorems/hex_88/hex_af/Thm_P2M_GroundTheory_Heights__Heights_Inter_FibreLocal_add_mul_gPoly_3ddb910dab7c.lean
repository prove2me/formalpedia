-- Prove2me | Theorems.hex_88.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_add_mul_gPoly_3ddb910dab7c
-- name    : P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_add_mul_gPoly_3ddb910dab7c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:31:38.034132+00:00
-- url     : https://prove2.me/theorems/88af3b94-6e9f-4872-9d93-66d7fef10193
-- title:
--   P2 M Ground Theory Heights  Heights Inter Fibre Local add mul g Poly 3ddb910dab7c: P2 M Ground Theory Heights  Heights Inter Fibre Local add mul g Poly 3ddb910dab7c
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Fibre Local add mul g Poly 3ddb910dab7c construction uses the P2 M Ground Theory Heights  Heights Inter Fibre Local add mul g Poly 3ddb910dab7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreLocal.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreLocal.lean#L19-L30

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

theorem P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_add_mul_gPoly_3ddb910dab7c (k : ℕ) :
    (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) * gPoly k = X 1 * (X 0 ^ (2 * k) - X 1 ^ (2 * k)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«FibreLocal».«add_mul_gPoly» := P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_add_mul_gPoly_3ddb910dab7c
