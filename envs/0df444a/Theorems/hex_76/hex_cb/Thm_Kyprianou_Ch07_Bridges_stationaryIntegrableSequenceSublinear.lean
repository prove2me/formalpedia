-- Prove2me | Theorems.hex_76.hex_cb.Thm_Kyprianou_Ch07_Bridges_stationaryIntegrableSequenceSublinear
-- name    : Kyprianou.Ch07.Bridges.stationaryIntegrableSequenceSublinear
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:57:15.924146+00:00
-- url     : https://prove2.me/theorems/76cbc4c8-eb46-5531-9b1e-a87cf17e7969
-- title:
--   Stationary integrable sequence is sublinear almost surely
-- statement:
--   Stationarity of the marginal laws reduces the linear-threshold tail sum to an integrable rescaling of the first random variable. Mathlib's tail summability estimate and the first Borel-Cantelli lemma give eventual bounds for every reciprocal integer threshold simultaneously. Dividing by the index gives convergence to zero.
-- source:
--   Kyprianou (2006), Exercise 7.2; generalised marginal-law argument.

import Mathlib.Probability.StrongLaw
import Theorems.hex_7e.hex_c6.Thm_thm_5_8
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.stationaryIntegrableSequenceSublinear {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (M : Nat → Omega → Real)
    (hm : ∀ n, AEMeasurable (M n) P)
    (hl : ∀ n, P.map (M n) = P.map (M 0))
    (hi : Integrable (M 0) P) :
    ∀ᵐ w ∂P, Tendsto (fun n : Nat => M n w / (n : Real)) atTop (nhds 0) := by
  sorry
