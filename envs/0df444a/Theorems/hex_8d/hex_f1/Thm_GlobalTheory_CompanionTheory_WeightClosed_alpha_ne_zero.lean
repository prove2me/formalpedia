-- Prove2me | Theorems.hex_8d.hex_f1.Thm_GlobalTheory_CompanionTheory_WeightClosed_alpha_ne_zero
-- name    : GlobalTheory.CompanionTheory.WeightClosed.alpha_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:16.582632+00:00
-- url     : https://prove2.me/theorems/8df10f6c-ae12-507a-afa1-96d474128df9
-- title:
--   Weight Closed: alpha ne zero
-- statement:
--   The Weight Closed construction uses the alpha ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightVectorExplicitFormula.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightVectorExplicitFormula.lean#L30-L37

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

theorem GlobalTheory.CompanionTheory.WeightClosed.alpha_ne_zero (h : M22) (hΔ : 0 < (Matrix.of h).det) :
    (h 0 0 : ℂ) + (h 1 0 : ℂ) * Complex.I ≠ 0 := by sorry
