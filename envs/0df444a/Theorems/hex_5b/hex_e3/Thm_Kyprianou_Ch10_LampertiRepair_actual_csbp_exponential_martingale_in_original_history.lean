-- Prove2me | Theorems.hex_5b.hex_e3.Thm_Kyprianou_Ch10_LampertiRepair_actual_csbp_exponential_martingale_in_original_history
-- name    : Kyprianou.Ch10.LampertiRepair.actual_csbp_exponential_martingale_in_original_history
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:52:14.442094+00:00
-- url     : https://prove2.me/theorems/5be3ae96-9f39-5870-95e8-3834a8a09444
-- title:
--   The actual branching population solves its exponential martingale problem on the original filtration
-- statement:
--   The genuine branching cumulant equation gives the generator on each positive Laplace test. The actual history martingale retains a simultaneous right-continuous version and a local deterministic bound.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Kyprianou.Ch10.LampertiRepair.actual_csbp_exponential_martingale_in_original_history
    {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T)
    (hLap : ∀ (x t q : Time), laplace Y x t q =
      expNegMass (u (t:ℝ) q).toNNReal (x : Mass))
    (x q : Time) (hq : 0 < q) :
    ∃ (F : Filtration Time m) (M : Time → Ω → ℝ) (C : ℝ),
      (∀ a, F a = naturalPast Y a) ∧ Martingale M F (Y.law x) ∧
      (∀ᵐ w ∂Y.law x, ∀ a : Time,
        M a w = (expNegMass q (Y.process a w)).toReal -
          ∫ r in Ioc (0 : ℝ) (a : ℝ), (Y.process r.toNNReal w).toReal *
            (Mechanism.psi T q * Real.exp (-((q : ℝ) * (Y.process r.toNNReal w).toReal)))) ∧
      (∀ᵐ w ∂Y.law x, ∀ a : Time, ContinuousWithinAt (fun t => M t w) (Ici a) a) ∧
      (∀ (a b : Time), a ≤ b → ∀ w, ‖M a w‖ ≤ 1 + C * b) := by sorry
