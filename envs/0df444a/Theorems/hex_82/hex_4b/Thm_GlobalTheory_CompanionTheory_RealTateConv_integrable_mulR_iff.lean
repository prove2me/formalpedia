-- Prove2me | Theorems.hex_82.hex_4b.Thm_GlobalTheory_CompanionTheory_RealTateConv_integrable_mulR_iff
-- name    : GlobalTheory.CompanionTheory.RealTateConv.integrable_mulR_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:03.696759+00:00
-- url     : https://prove2.me/theorems/824b8116-deb8-5eae-a664-92162e1ba390
-- title:
--   Real Tate Conv: integrable mul R iff
-- statement:
--   The Real Tate Conv construction uses the integrable mul R iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanTateIntegral.lean#L25-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanTateIntegral.lean#L25-L40

import Mathlib
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_30.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanTateIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Ad3 Set Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealTateConv

theorem GlobalTheory.CompanionTheory.RealTateConv.integrable_mulR_iff (g : ℝ → ℂ) :
    Integrable (fun a : ℝˣ => g a) mulR ↔ Integrable (fun x : ℝ => |x|⁻¹ • g x) volume := by sorry
