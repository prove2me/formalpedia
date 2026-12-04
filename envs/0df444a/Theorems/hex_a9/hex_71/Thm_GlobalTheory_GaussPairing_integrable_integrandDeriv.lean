-- Prove2me | Theorems.hex_a9.hex_71.Thm_GlobalTheory_GaussPairing_integrable_integrandDeriv
-- name    : GlobalTheory.GaussPairing.integrable_integrandDeriv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:06:29.709095+00:00
-- url     : https://prove2.me/theorems/a9712806-a8da-5933-8662-f777ba65c081
-- title:
--   Gauss Pairing: integrable integrand Deriv
-- statement:
--   The Gauss Pairing construction uses the integrable integrand Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L128-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L128-L133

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

theorem GlobalTheory.GaussPairing.integrable_integrandDeriv {B : V →L[ℝ] V →L[ℝ] ℂ} {ε : ℝ} (hε : 0 < ε)
    (hB : ∀ x, (B x x).re ≤ -(ε * ‖x‖ ^ 2)) (ys : List (V →L[ℝ] V →L[ℝ] ℂ)) :
    Integrable (integrandDeriv ys B) μ := by sorry
