-- Prove2me | Theorems.hex_60.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Targets_Positivity_full_ae9d405e69a5
-- name    : P2M_GroundTheory_Heights__Heights_Targets_Positivity_full_ae9d405e69a5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:29:00.22432+00:00
-- url     : https://prove2.me/theorems/60f77ece-0d52-5183-89ad-92c7702cd211
-- title:
--   P2 M Ground Theory Heights  Heights Targets Positivity full ae9d405e69a5: P2 M Ground Theory Heights  Heights Targets Positivity full ae9d405e69a5
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Positivity full ae9d405e69a5 construction uses the P2 M Ground Theory Heights  Heights Targets Positivity full ae9d405e69a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/SegreAssembly.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/SegreAssembly.lean#L19-L21

import Mathlib
import Definitions.hex_92.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartDimBound
import Definitions.hex_83.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartFiniteIrrel
import Definitions.hex_ea.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreComponent
import Definitions.hex_63.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreDivisor
import Definitions.hex_f6.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_Positivity
import Definitions.hex_51.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreAssembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
universe u v w

theorem P2M_GroundTheory_Heights__Heights_Targets_Positivity_full_ae9d405e69a5 {K : Type u} [Fintype K] (F : Type w) [Field F] (ι : K → Type v)
    [∀ k, Fintype (ι k)] : ReciprocityTheory.ChartRestriction.G.AI.I1.PositivityStatement F ι := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«Positivity».«full» := P2M_GroundTheory_Heights__Heights_Targets_Positivity_full_ae9d405e69a5
