-- Prove2me | Theorems.hex_69.hex_2b.Thm_GlobalTheory_CompanionTheory_WeightClosed_finiteRing_sq_sub_mul_sq_eq_of_card
-- name    : GlobalTheory.CompanionTheory.WeightClosed.finiteRing_sq_sub_mul_sq_eq_of_card
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:09:09.037033+00:00
-- url     : https://prove2.me/theorems/692b78b4-573a-55c0-986c-2d4cd0559634
-- title:
--   Weight Closed: finite Ring sq sub mul sq eq of card
-- statement:
--   The Weight Closed construction uses the finite Ring sq sub mul sq eq of card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightVectorExplicitFormula.lean#L39-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightVectorExplicitFormula.lean#L39-L91

import Mathlib
import Definitions.hex_f8.hex_f3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_StepsD
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeightClosed

theorem GlobalTheory.CompanionTheory.WeightClosed.finiteRing_sq_sub_mul_sq_eq_of_card (k : ℕ) (hk : 3 ≤ k) (h : M22) (hΔ : 0 < (Matrix.of h).det) :
    w0 k h = (((Matrix.of h).det : ℝ) : ℂ) ^ (k - 1) *
      ((h 0 0 : ℂ) + (h 1 0 : ℂ) * Complex.I) ^ (-(2 * (k : ℤ) - 1)) *
      Complex.exp (2 * Real.pi * Complex.I *
        (((h 0 1 : ℂ) + (h 1 1 : ℂ) * Complex.I) / ((h 0 0 : ℂ) + (h 1 0 : ℂ) * Complex.I))) := by sorry
