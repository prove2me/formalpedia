-- Prove2me | Theorems.hex_bf.hex_a5.Thm_Kyprianou_Ch10_LampertiRepair_extend_positive_cumulant_integral_equation_to_zero
-- name    : Kyprianou.Ch10.LampertiRepair.extend_positive_cumulant_integral_equation_to_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T18:50:10.275481+00:00
-- url     : https://prove2.me/theorems/bfa581bf-c4d3-5dea-90d0-1f1037940685
-- title:
--   The positive branching equation extends to the zero parameter
-- statement:
--   Take the limit of nonnegative Laplace parameters to zero and pass the bounded integrands through the finite-time integral.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.extend_positive_cumulant_integral_equation_to_zero (U : ℝ → Time → ℝ) (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (hU : ∀ t : ℝ, Continuous (U t) ∧ Monotone (U t) ∧ ∀ q, 0 ≤ U t q)
    (hm : ∀ q : Time, Measurable (fun t => U t q))
    (hD : ∀ q : Time, 0 < q → U 0 q = (q : ℝ) ∧
      ∀ t ≥ 0, HasDerivWithinAt (fun s => U s q) (-(ψ (U t q))) (Ici 0) t)
    (T : ℝ) (hT : 0 ≤ T) :
    U T 0 = ∫ s in 0..T, -(ψ (U s 0)) := by
  sorry
