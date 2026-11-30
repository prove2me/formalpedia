-- Prove2me | Theorems.hex_52.hex_83.Thm_P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_mem_resAbove_4fbe1e4a2e18
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_mem_resAbove_4fbe1e4a2e18
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:17:26.401748+00:00
-- url     : https://prove2.me/theorems/528343c1-efe3-544f-9d38-b9d15b647ee4
-- title:
--   P2 M Ground Theory Heights  Heights Targets Res Above Cover mem res Above 4fbe1e4a2e18: P2 M Ground Theory Heights  Heights Targets Res Above Cover mem res Above 4fbe1e4a2e18
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Res Above Cover mem res Above 4fbe1e4a2e18 construction uses the P2 M Ground Theory Heights  Heights Targets Res Above Cover mem res Above 4fbe1e4a2e18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PResAboveCover.lean#L132-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PResAboveCover.lean#L132-L149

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

theorem P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_mem_resAbove_4fbe1e4a2e18 {P J : Ideal (MRing ι)} {e n : ℕ} (R : AnLogRes P J e)
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) {y : Fin n → ℂ} {z : (Σ k, ι k) → ℂ}
    (hz : Ψ (segre z) = Fin.cons 1 y) {x : R.X} (h : SameOrbit z (R.lift x x)) :
    x ∈ resAbove R Ψ y (segre z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ResAboveCover».«mem_resAbove» := P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_mem_resAbove_4fbe1e4a2e18
