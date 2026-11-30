-- Prove2me | Theorems.hex_b0.hex_7e.Thm_Kyprianou_Ch05_creepingNearOneFromMassBalanceV1
-- name    : Kyprianou.Ch05.creepingNearOneFromMassBalanceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:07:57.722244+00:00
-- url     : https://prove2.me/theorems/b07ee82e-53fa-4d5c-9cf8-2ce48c54d29c
-- title:
--   creepingNearOneFromMassBalanceV1
-- statement:
--   The jump mass is bounded by the truncated Lévy integral and the killing mass by the length of the positive interval times the density bound. Both tend to zero. The pointwise mass balance then gives the right limit one of the creeping probability.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), near-zero creeping

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic.Linarith
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.creepingNearOneFromMassBalanceV1
    (p : ℝ → ℝ) (U Pi : Measure ℝ) [SigmaFinite U] [SigmaFinite Pi]
    (d eta : ℝ) (hd : 0 < d) (he : 0 ≤ eta)
    (hP : ∀ x : ℝ, 0 < x → 0 ≤ p x ∧ p x ≤ 1)
    (hU : U ≤ (ENNReal.ofReal d)⁻¹ • (volume : Measure ℝ))
    (hSupp : U (Iic 0) = 0)
    (hPi : Pi (Iic 0) = 0)
    (hInt : (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (min (1 : ℝ) z) ∂Pi) < ⊤)
    (hBal : ∀ x : ℝ, 0 < x → ENNReal.ofReal (p x) +
       jumpPotentialKernel U Pi x (Ioi 0) (Icc 0 x) +
       ENNReal.ofReal eta * U (Iic x) = 1) :
    Tendsto p (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1) := by sorry
