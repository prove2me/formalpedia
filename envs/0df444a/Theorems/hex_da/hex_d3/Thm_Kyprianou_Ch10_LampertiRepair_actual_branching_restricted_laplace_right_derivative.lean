-- Prove2me | Theorems.hex_da.hex_d3.Thm_Kyprianou_Ch10_LampertiRepair_actual_branching_restricted_laplace_right_derivative
-- name    : Kyprianou.Ch10.LampertiRepair.actual_branching_restricted_laplace_right_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T04:51:06.405252+00:00
-- url     : https://prove2.me/theorems/dad33a7e-0bab-598c-a8b1-b9351d50fb4f
-- title:
--   Branching generators under every event in the actual population history
-- statement:
--   Use the exact original path Markov law and apply the dominated branching generator to the restricted current-state law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_branching_restricted_laplace_right_derivative
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T)
    (hLap : ∀ (x t q : Time), laplace Y x t q =
      expNegMass (u (t:ℝ) q).toNNReal (x : Mass))
    (x s q : Time) (hq : 0 < q) (A : Set Ω)
    (hA : MeasurableSet[naturalPast Y s] A) :
    HasDerivWithinAt
      (fun h : ℝ => ∫ w in A, (expNegMass q (Y.process (s + h.toNNReal) w)).toReal ∂Y.law x)
      (∫ w in A, Mechanism.psi T q *
        ((Y.process s w).toReal * Real.exp (-((q : ℝ) * (Y.process s w).toReal))) ∂Y.law x)
      (Ici (0 : ℝ)) 0 := by sorry
