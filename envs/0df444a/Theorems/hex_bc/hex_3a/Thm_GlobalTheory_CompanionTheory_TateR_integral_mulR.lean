-- Prove2me | Theorems.hex_bc.hex_3a.Thm_GlobalTheory_CompanionTheory_TateR_integral_mulR
-- name    : GlobalTheory.CompanionTheory.TateR.integral_mulR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:33.138165+00:00
-- url     : https://prove2.me/theorems/bc3a0817-a9f9-5df3-a90e-d0bbcedce0cf
-- title:
--   Tate R: integral mul R
-- statement:
--   The Tate R construction uses the integral mul R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValMeasurableEmbedding.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValMeasurableEmbedding.lean#L41-L46

import Mathlib
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateR

theorem GlobalTheory.CompanionTheory.TateR.integral_mulR (F : ℝ → ℂ) : ∫ a : ℝˣ, F a ∂mulR = ∫ x : ℝ, ((|x|⁻¹ : ℝ) : ℂ) * F x := by sorry
