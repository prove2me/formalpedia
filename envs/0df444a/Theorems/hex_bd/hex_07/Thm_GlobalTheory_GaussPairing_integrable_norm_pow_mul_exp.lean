-- Prove2me | Theorems.hex_bd.hex_07.Thm_GlobalTheory_GaussPairing_integrable_norm_pow_mul_exp
-- name    : GlobalTheory.GaussPairing.integrable_norm_pow_mul_exp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:03:10.143203+00:00
-- url     : https://prove2.me/theorems/bd07ca0f-9f02-5523-b21d-dd9d1ecc3c03
-- title:
--   Gauss Pairing: integrable norm pow mul exp
-- statement:
--   The Gauss Pairing construction uses the integrable norm pow mul exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L68-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L68-L76

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianPairingIntegralContDiffNeZeroDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.GaussPairing
open Metric Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

theorem GlobalTheory.GaussPairing.integrable_norm_pow_mul_exp (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : V => ‖x‖ ^ n * Real.exp (-b * ‖x‖ ^ 2)) μ := by sorry
