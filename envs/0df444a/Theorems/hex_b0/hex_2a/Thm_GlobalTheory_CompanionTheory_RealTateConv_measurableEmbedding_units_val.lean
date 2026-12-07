-- Prove2me | Theorems.hex_b0.hex_2a.Thm_GlobalTheory_CompanionTheory_RealTateConv_measurableEmbedding_units_val
-- name    : GlobalTheory.CompanionTheory.RealTateConv.measurableEmbedding_units_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:12.131922+00:00
-- url     : https://prove2.me/theorems/b02a575b-7130-56ad-b5d4-c50834f218ba
-- title:
--   Real Tate Conv: measurable Embedding units val
-- statement:
--   The Real Tate Conv construction uses the measurable Embedding units val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanTateIntegral.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanTateIntegral.lean#L17-L23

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

theorem GlobalTheory.CompanionTheory.RealTateConv.measurableEmbedding_units_val : MeasurableEmbedding (Units.val : ℝˣ → ℝ) := by sorry
