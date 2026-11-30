-- Prove2me | Theorems.hex_6f.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_blockGram_eq_0995147e2ed2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_blockGram_eq_0995147e2ed2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:16:37.863828+00:00
-- url     : https://prove2.me/theorems/6fa928fc-3fff-5402-9db6-3f1517a6faed
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi block Gram eq 0995147e2ed2: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi block Gram eq 0995147e2ed2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi block Gram eq 0995147e2ed2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi block Gram eq 0995147e2ed2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L338-L399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L338-L399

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
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω]
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_blockGram_eq_0995147e2ed2 (d₀ : HSMBlockDatum D K ι Ω) (M : Matrix (Ix (Fin r)) (ι d₀.k₀) ℤ)
    (N : Matrix (ι d₀.k₀) (Ix (Fin r)) ℤ) (d' : HSMDatum D Ω (Fin r)) (hIm : IsBlockImage d₀.y d₀.k₀ M N d'.x)
    (hmet : ∀ z ∈ mcPts (mCoordIdeal d₀.y), d₀.A.h z = d'.m.ρ (blockMapC d₀.k₀ M z))
    (hint : ∀ g : (Ix (Fin r) → ℂ) → ℂ, ContinuousOn g {0}ᶜ → (∀ (c : ℂ) z, c ≠ 0 → g (c • z) = g z) →
      ∫ a, g (resPt d' a) ∂d'.dV = ∫ a, g (blockMapC d₀.k₀ M (blockPt d₀ a)) ∂d₀.dV)
    (n : ℕ) {s : ℕ} (b : Fin s → MvPolynomial (Σ k, ι k) ℚ)
    (hb : ∀ j, ∃ f : MRing ι, IsMultiHomog f (blockDeg d₀.k₀ n) ∧ b j = map (Int.castRingHom ℚ) f) :
    blockGram d₀ n b = resGram d' n fun j => fwdQ d₀.k₀ N (b j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageChi».«blockGram_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_blockGram_eq_0995147e2ed2
