-- Prove2me | Theorems.hex_b7.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Targets_eventually_mul_pow_le_shift_c29f042c10a5
-- name    : P2M_GroundTheory_Heights__Heights_Targets_eventually_mul_pow_le_shift_c29f042c10a5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:44:47.901738+00:00
-- url     : https://prove2.me/theorems/b7686a8f-ea56-53a3-bacf-cbd445bc78bd
-- title:
--   P2 M Ground Theory Heights  Heights Targets eventually mul pow le shift c29f042c10a5: P2 M Ground Theory Heights  Heights Targets eventually mul pow le shift c29f042c10a5
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets eventually mul pow le shift c29f042c10a5 construction uses the P2 M Ground Theory Heights  Heights Targets eventually mul pow le shift c29f042c10a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNefCountLower.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNefCountLower.lean#L48-L58

import Mathlib
import Definitions.hex_5c.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountLower
import Definitions.hex_6c.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountAlongMultiples
import Definitions.hex_50.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefSmallSectionEventually
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
import Definitions.hex_b8.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsCoordNeZero
import Definitions.hex_82.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNefCountLower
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Targets_eventually_mul_pow_le_shift_c29f042c10a5 (D L : ℕ) {b c : ℝ} (hc : 0 < c) (hbc : b < c) :
    ∀ᶠ n : ℕ in atTop, b * (n : ℝ) ^ (D + 1) ≤ c * ((n : ℝ) - L) ^ (D + 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«eventually_mul_pow_le_shift» := P2M_GroundTheory_Heights__Heights_Targets_eventually_mul_pow_le_shift_c29f042c10a5
