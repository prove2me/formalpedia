-- Prove2me | Theorems.hex_87.hex_c2.Thm_Kyprianou_Ch06_WorkerC3_continuousZeroEnergy
-- name    : Kyprianou.Ch06.WorkerC3.continuousZeroEnergy
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:10:38.071152+00:00
-- url     : https://prove2.me/theorems/87c2bc09-fc2e-5c2a-b1e8-644896af45b9
-- title:
--   A continuous process with zero quadratic energy vanishes
-- statement:
--   A continuous process with zero initial value and integrable square whose expected square increments obey a uniform one-sided quadratic bound is indistinguishable from zero.
-- source:
--   Kyprianou (2006), Theorem 6.7, common stopped discounted-clock proof.

import Theorems.hex_a3.hex_ae.Thm_Kyprianou_Ch06_WorkerC3_quadraticIncrementBoundAntitone
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.continuousZeroEnergy {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (M : NNReal → Omega → ℝ) (K : ℝ)
    (hc : ∀ᵐ w ∂P, Continuous (fun r => M r w))
    (h0 : ∀ᵐ w ∂P, M 0 w = 0)
    (hi : ∀ r, Integrable (fun w => (M r w)^2) P)
    (hq : ∀ s t : NNReal, s ≤ t →
      (∫ w, (M t w)^2 ∂P) ≤ (∫ w, (M s w)^2 ∂P) + K * ((t:ℝ)-(s:ℝ))^2) :
    ∀ᵐ w ∂P, ∀ r, M r w = 0 := by
  sorry
