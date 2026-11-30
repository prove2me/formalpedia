-- Prove2me | Theorems.hex_b1.hex_00.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NonvanishingDense_aeval_map_rat_f04c84b1428f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NonvanishingDense_aeval_map_rat_f04c84b1428f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:19:53.054806+00:00
-- url     : https://prove2.me/theorems/b100e205-a7a5-59be-a3cf-e4dec3489e84
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nonvanishing Dense aeval map rat f04c84b1428f: P2 M Ground Theory Heights  Heights Hilbert Samuel Nonvanishing Dense aeval map rat f04c84b1428f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nonvanishing Dense aeval map rat f04c84b1428f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nonvanishing Dense aeval map rat f04c84b1428f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNonvanishingDense.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNonvanishingDense.lean#L10-L13

import Mathlib
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_e1.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatPrimeDense
import Definitions.hex_d0.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNonvanishingDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NonvanishingDense_aeval_map_rat_f04c84b1428f {σ : Type} (z : σ → ℂ) (g : MvPolynomial σ ℤ) :
    aeval z (map (Int.castRingHom ℚ) g) = eval z (map (Int.castRingHom ℂ) g) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NonvanishingDense».«aeval_map_rat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NonvanishingDense_aeval_map_rat_f04c84b1428f
