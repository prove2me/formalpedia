-- Prove2me | Theorems.hex_d7.hex_01.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_eventually_error_le_aa449546e842
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_eventually_error_le_aa449546e842
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:27:14.684129+00:00
-- url     : https://prove2.me/theorems/d701fe52-f40a-51b0-a1b3-ba5395a0c289
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel eventually error le aa449546e842: P2 M Ground Theory Heights  Heights Hilbert Samuel eventually error le aa449546e842
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel eventually error le aa449546e842 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel eventually error le aa449546e842 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/UnipotentCharacter.lean#L109-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/UnipotentCharacter.lean#L109-L173

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_77.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLatticeCount
import Definitions.hex_aa.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallBallVolume
import Definitions.hex_4e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_UnipotentCharacter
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics Module
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_eventually_error_le_aa449546e842 (D : ℕ) (C c : ℝ) (hc : 0 ≤ c) (r : ℕ → ℕ)
    (hr : ∀ n, (r n : ℝ) ≤ C * ((n : ℝ) + 1) ^ D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log 6 + (r n : ℝ) * Real.log (1 + r n * c) ≤
      ε * ((n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«eventually_error_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_eventually_error_le_aa449546e842
