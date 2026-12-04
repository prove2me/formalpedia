-- Prove2me | Theorems.hex_9e.hex_74.Thm_GlobalTheory_GaussPairing_toCont_apply
-- name    : GlobalTheory.GaussPairing.toCont_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:02:00.267458+00:00
-- url     : https://prove2.me/theorems/9e74223e-9ba9-5922-8096-cf5529283c3d
-- title:
--   Gauss Pairing: to Cont apply
-- statement:
--   The Gauss Pairing construction uses the to Cont apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L190-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L190-L190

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
omit [MeasurableSpace V] [BorelSpace V]

theorem GlobalTheory.GaussPairing.toCont_apply (N : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) (x y : V) : toCont N x y = N x y := by sorry

attribute [defeq] GlobalTheory.GaussPairing.toCont_apply
