-- Prove2me | Theorems.hex_63.hex_1d.Thm_GlobalTheory_GaussPairing_hasFDerivAt_integrand
-- name    : GlobalTheory.GaussPairing.hasFDerivAt_integrand
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:06:35.521792+00:00
-- url     : https://prove2.me/theorems/631d19f4-fac4-5797-addd-30c0b8c21632
-- title:
--   Gauss Pairing: has FDeriv At integrand
-- statement:
--   The Gauss Pairing construction uses the has FDeriv At integrand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L108-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L108-L115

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

theorem GlobalTheory.GaussPairing.hasFDerivAt_integrand (ys : List (V →L[ℝ] V →L[ℝ] ℂ)) (B : V →L[ℝ] V →L[ℝ] ℂ) (x : V) :
    HasFDerivAt (fun B' : V →L[ℝ] V →L[ℝ] ℂ => Complex.exp (B' x x) * diagProd ys x)
      (integrandDeriv ys B x) B := by sorry
