-- Prove2me | Theorems.hex_bc.hex_a7.Thm_GlobalTheory_CompanionTheory_RealTateConv_integrable_mulR_abs_rpow_mul_one_add_rpow_neg
-- name    : GlobalTheory.CompanionTheory.RealTateConv.integrable_mulR_abs_rpow_mul_one_add_rpow_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:50:43.89212+00:00
-- url     : https://prove2.me/theorems/bca7c21d-45d9-5964-8a20-237b6a1bc1f8
-- title:
--   Real Tate Conv: integrable mul R abs rpow mul one add rpow neg
-- statement:
--   The Real Tate Conv construction uses the integrable mul R abs rpow mul one add rpow neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrablePowerWeightUnits.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrablePowerWeightUnits.lean#L10-L27

import Mathlib
import Definitions.hex_16.hex_37.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdFormOf
import Definitions.hex_30.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanTateIntegral
import Definitions.hex_ff.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightRealStatement
import Definitions.hex_b7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealTateConv

theorem GlobalTheory.CompanionTheory.RealTateConv.integrable_mulR_abs_rpow_mul_one_add_rpow_neg :
    ∀ (q N : ℝ), 0 < q → q < N →
      MeasureTheory.Integrable (fun a : ℝˣ => |(a : ℝ)| ^ q * (1 + |(a : ℝ)|) ^ (-N)) Ad3.mulR := by sorry
