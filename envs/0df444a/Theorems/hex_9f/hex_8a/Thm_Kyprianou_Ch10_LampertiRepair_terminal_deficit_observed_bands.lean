-- Prove2me | Theorems.hex_9f.hex_8a.Thm_Kyprianou_Ch10_LampertiRepair_terminal_deficit_observed_bands
-- name    : Kyprianou.Ch10.LampertiRepair.terminal_deficit_observed_bands
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:26:31.024502+00:00
-- url     : https://prove2.me/theorems/9f8a02db-898d-5b8b-b233-aa3169f2cae5
-- title:
--   An observed population band controls the later Laplace deficit on its original history
-- statement:
--   Use the actual conditional Markov Laplace identity. When the short-time unit-parameter cumulant is between one-half and two, small observed mass gives an upper bound and large observed mass gives a positive lower bound for the terminal deficit.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.WithDensity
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

theorem Kyprianou.Ch10.LampertiRepair.terminal_deficit_observed_bands
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (u : ℝ → Time → ℝ)
    (hLap : ∀ (x t q : Time), laplace Y x t q = expNegMass (u t q).toNNReal (x : Mass))
    (x s h a e : Time) (A : Set Ω)
    (hA : MeasurableSet[naturalPast Y s] A)
    (hlo : (1/2 : Time) ≤ (u h 1).toNNReal) (hhi : (u h 1).toNNReal ≤ 2) :
    let Q := (Y.law x).withDensity (fun w => 1-expNegMass 1 (Y.process (s+h) w))
    ((∀ w ∈ A, Y.process s w ≤ (e : Mass)) → Q A ≤ ENNReal.ofReal (2*(e : ℝ)) * Y.law x A) ∧
    ((∀ w ∈ A, (a : Mass) ≤ Y.process s w) → ENNReal.ofReal (1-Real.exp (-((a : ℝ)/2))) *
      Y.law x A ≤ Q A) := by sorry
