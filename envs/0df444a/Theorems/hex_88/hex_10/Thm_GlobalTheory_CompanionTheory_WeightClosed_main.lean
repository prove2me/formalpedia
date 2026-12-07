-- Prove2me | Theorems.hex_88.hex_10.Thm_GlobalTheory_CompanionTheory_WeightClosed_main
-- name    : GlobalTheory.CompanionTheory.WeightClosed.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:29.502833+00:00
-- url     : https://prove2.me/theorems/8810a91f-844b-5c47-9955-b571b687245b
-- title:
--   Weight Closed: main
-- statement:
--   The Weight Closed construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightVectorExplicitFormula.lean#L95-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightVectorExplicitFormula.lean#L95-L96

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

theorem GlobalTheory.CompanionTheory.WeightClosed.main : ∀ (k : ℕ), 3 ≤ k → ∀ h : Ad3.LR.M22, 0 < (Matrix.of h).det → Ad3.LR.w0 k h = (((Matrix.of h).det : ℝ) : ℂ) ^ (k - 1) * ((h 0 0 : ℂ) + (h 1 0 : ℂ) * Complex.I) ^ (-(2 * (k : ℤ) - 1)) * Complex.exp (2 * Real.pi * Complex.I * (((h 0 1 : ℂ) + (h 1 1 : ℂ) * Complex.I) / ((h 0 0 : ℂ) + (h 1 0 : ℂ) * Complex.I))) := by sorry
