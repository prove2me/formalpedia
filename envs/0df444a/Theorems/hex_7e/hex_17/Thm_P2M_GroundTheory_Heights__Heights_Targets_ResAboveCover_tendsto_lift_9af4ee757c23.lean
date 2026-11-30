-- Prove2me | Theorems.hex_7e.hex_17.Thm_P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_tendsto_lift_9af4ee757c23
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_tendsto_lift_9af4ee757c23
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:16:38.525204+00:00
-- url     : https://prove2.me/theorems/7e17536d-5396-5e07-9fb4-5d28ed3578f8
-- title:
--   P2 M Ground Theory Heights  Heights Targets Res Above Cover tendsto lift 9af4ee757c23: P2 M Ground Theory Heights  Heights Targets Res Above Cover tendsto lift 9af4ee757c23
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Res Above Cover tendsto lift 9af4ee757c23 construction uses the P2 M Ground Theory Heights  Heights Targets Res Above Cover tendsto lift 9af4ee757c23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PResAboveCover.lean#L65-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PResAboveCover.lean#L65-L76

import Mathlib
import Definitions.hex_54.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsResAboveCover
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_48.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PResAboveCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial Topology Filter ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_tendsto_lift_9af4ee757c23 {P J : Ideal (MRing ι)} {e : ℕ} (R : AnLogRes P J e) (x : R.X) :
    Tendsto (R.lift x) (𝓝 x) (𝓝 (R.lift x x)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ResAboveCover».«tendsto_lift» := P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_tendsto_lift_9af4ee757c23
