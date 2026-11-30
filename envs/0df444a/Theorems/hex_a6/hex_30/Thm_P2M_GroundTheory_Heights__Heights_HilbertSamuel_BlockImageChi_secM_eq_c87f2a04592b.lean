-- Prove2me | Theorems.hex_a6.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_secM_eq_c87f2a04592b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_secM_eq_c87f2a04592b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:19:54.711941+00:00
-- url     : https://prove2.me/theorems/a63025cf-a536-5ebb-bbc3-303e6b67697f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi sec M eq c87f2a04592b: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi sec M eq c87f2a04592b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi sec M eq c87f2a04592b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi sec M eq c87f2a04592b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L191-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L191-L205

import Mathlib
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
import Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageChi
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}
  {Ω : Type} [Field Ω] [CharZero Ω]
variable {y : (Σ k, ι k) → Ω} {k₀ : K} {M : Matrix (Ix (Fin r)) (ι k₀) ℤ} {N : Matrix (ι k₀) (Ix (Fin r)) ℤ}
  {x : Ix (Fin r) → Ω}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_secM_eq_c87f2a04592b (h : IsBlockImage y k₀ M N x) (n : ℕ) :
    secM y (blockDeg k₀ n) = (sec ℤ x n).toAddSubgroup := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageChi».«secM_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_secM_eq_c87f2a04592b
