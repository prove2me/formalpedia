-- Prove2me | Theorems.hex_68.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isSecBasisM_back_b446cfb1178f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isSecBasisM_back_b446cfb1178f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:18:28.201285+00:00
-- url     : https://prove2.me/theorems/68f594f1-b4f6-5d09-ba28-fc1c2dfd0b45
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi is Sec Basis M back b446cfb1178f: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi is Sec Basis M back b446cfb1178f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi is Sec Basis M back b446cfb1178f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi is Sec Basis M back b446cfb1178f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L224-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L224-L237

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isSecBasisM_back_b446cfb1178f (h : IsBlockImage y k₀ M N x) {n s : ℕ} {b : Fin s → MvPolynomial (Ix (Fin r)) ℚ}
    (hb : IsSecBasis x n b) : IsSecBasisM y k₀ n fun j => backQ k₀ M (b j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageChi».«isSecBasisM_back» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isSecBasisM_back_b446cfb1178f
