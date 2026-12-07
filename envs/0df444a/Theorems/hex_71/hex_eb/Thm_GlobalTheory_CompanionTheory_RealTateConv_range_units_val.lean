-- Prove2me | Theorems.hex_71.hex_eb.Thm_GlobalTheory_CompanionTheory_RealTateConv_range_units_val
-- name    : GlobalTheory.CompanionTheory.RealTateConv.range_units_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:02.527981+00:00
-- url     : https://prove2.me/theorems/71eb2f1b-957d-5476-af85-26b8c7b11730
-- title:
--   Real Tate Conv: range units val
-- statement:
--   The Real Tate Conv construction uses the range units val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanTateIntegral.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanTateIntegral.lean#L8-L15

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

theorem GlobalTheory.CompanionTheory.RealTateConv.range_units_val : Set.range (Units.val : ℝˣ → ℝ) = {0}ᶜ := by sorry
