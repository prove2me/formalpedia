-- Prove2me | Theorems.hex_80.hex_75.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_integrable_kernel_d5d02e714d78
-- name    : P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_integrable_kernel_d5d02e714d78
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:29:39.275127+00:00
-- url     : https://prove2.me/theorems/8075b2a5-9d6c-5c6a-b702-a00ecb2c8cf5
-- title:
--   P2 M Ground Theory Heights  Heights Inter Fibre Local integrable kernel d5d02e714d78: P2 M Ground Theory Heights  Heights Inter Fibre Local integrable kernel d5d02e714d78
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Fibre Local integrable kernel d5d02e714d78 construction uses the P2 M Ground Theory Heights  Heights Inter Fibre Local integrable kernel d5d02e714d78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreLocal.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreLocal.lean#L42-L45

import Mathlib
import Definitions.hex_f9.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaA
import Definitions.hex_eb.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaB
import Definitions.hex_c5.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Assembly
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_48.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFibreLocal
import Theorems.hex_b6.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integrable_kernel_6c9cb51e51b8
import Theorems.hex_46.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_integrable_kernel_e639ffba81da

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

theorem P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_integrable_kernel_d5d02e714d78 :
    Integrable (fun p : S2 × S2 => (1 / 2 : ℝ) * Real.log ((1 - inner ℝ (p.1 : E3) (p.2 : E3)) / 2))
      (sphereMeasure.prod sphereMeasure) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«FibreLocal».«integrable_kernel» := P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_integrable_kernel_d5d02e714d78
