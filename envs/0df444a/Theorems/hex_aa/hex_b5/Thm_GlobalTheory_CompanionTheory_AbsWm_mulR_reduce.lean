-- Prove2me | Theorems.hex_aa.hex_b5.Thm_GlobalTheory_CompanionTheory_AbsWm_mulR_reduce
-- name    : GlobalTheory.CompanionTheory.AbsWm.mulR_reduce
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:49.802623+00:00
-- url     : https://prove2.me/theorems/aab52778-dc9c-505c-98c2-3fe2328b1469
-- title:
--   Abs Wm: mul R reduce
-- statement:
--   The Abs Wm construction uses the mul R reduce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsIntegralTranslatesBound.lean#L74-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsIntegralTranslatesBound.lean#L74-L115

import Mathlib
import Definitions.hex_94.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_ComplexMatrixMajorantIntegrable
import Definitions.hex_30.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanTateIntegral
import Definitions.hex_ec.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealLocalFunctionalEquation
import Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Set
open Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AbsWm
open GlobalTheory.CompanionTheory.WmFE (jj nn)

theorem GlobalTheory.CompanionTheory.AbsWm.mulR_reduce (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (f : ℝ → ℝ) (hf : ∀ x, ε * x < 0 → f x = 0)
    (hi : IntegrableOn (fun x : ℝ => x⁻¹ * f (ε * x)) (Ioi 0)) :
    Integrable (fun a : ℝˣ => f a) mulR ∧
      ∫ a : ℝˣ, f a ∂mulR = ∫ x in Ioi (0 : ℝ), x⁻¹ * f (ε * x) := by sorry
