-- Prove2me | Theorems.hex_a7.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeBigDimensionOne_le_limsup_div_07bf1c328c13
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeBigDimensionOne_le_limsup_div_07bf1c328c13
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:04:07.736448+00:00
-- url     : https://prove2.me/theorems/a7b3f496-c026-576b-bfde-0a82ac355949
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Big Dimension One le limsup div 07bf1c328c13: P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Big Dimension On
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Big Dimension One le limsup div 07bf1c328c13 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Big Dimension One le limsup div 07bf1c328c13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LeLimsupDiv.lean#L15-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LeLimsupDiv.lean#L15-L38

import Mathlib
import Definitions.hex_0a.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsFurther
import Definitions.hex_09.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCurveSmallCountLower
import Definitions.hex_6a.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionPointHeight
import Definitions.hex_1d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LeLimsupDiv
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeBigDimensionOne

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeBigDimensionOne_le_limsup_div_07bf1c328c13 {u : ℕ → ℝ} {T C C' : ℝ}
    (hlo : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * T - C ≤ u n) (hup : ∀ n : ℕ, u n ≤ C' * ((n : ℝ) + 1)) :
    T ≤ limsup (fun n : ℕ => u n / n) atTop := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ArithmeticVolumeBigDimensionOne».«le_limsup_div» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeBigDimensionOne_le_limsup_div_07bf1c328c13
