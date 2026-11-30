-- Prove2me | Theorems.hex_5f.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_sameOrbit_trans_02bc7cc096cd
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_sameOrbit_trans_02bc7cc096cd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:17:26.467232+00:00
-- url     : https://prove2.me/theorems/5fcc2b2e-d477-5460-8b47-4c697a8500bf
-- title:
--   P2 M Ground Theory Heights  Heights Targets Res Above Cover same Orbit trans 02bc7cc096cd: P2 M Ground Theory Heights  Heights Targets Res Above Cover same Orbit trans 02bc7cc096cd
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Res Above Cover same Orbit trans 02bc7cc096cd construction uses the P2 M Ground Theory Heights  Heights Targets Res Above Cover same Orbit trans 02bc7cc096cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PResAboveCover.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PResAboveCover.lean#L23-L27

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
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_sameOrbit_trans_02bc7cc096cd {a b d : (Σ k, ι k) → ℂ} (h₁ : SameOrbit a b)
    (h₂ : SameOrbit b d) : SameOrbit a d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ResAboveCover».«sameOrbit_trans» := P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_sameOrbit_trans_02bc7cc096cd
