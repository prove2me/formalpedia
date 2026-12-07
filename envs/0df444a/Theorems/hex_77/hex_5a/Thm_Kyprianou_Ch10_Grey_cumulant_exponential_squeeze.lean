-- Prove2me | Theorems.hex_77.hex_5a.Thm_Kyprianou_Ch10_Grey_cumulant_exponential_squeeze
-- name    : Kyprianou.Ch10.Grey.cumulant_exponential_squeeze
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:51:58.80249+00:00
-- url     : https://prove2.me/theorems/775aa4c2-2813-53f2-96df-6800d6621918
-- title:
--   Linear mechanism bounds squeeze the true branching cumulant
-- statement:
--   A nonnegative mechanism makes the population cumulant nonincreasing in time. Two integrating factors then give lower and upper exponential comparison on the strip from zero to the initial parameter.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.cumulant_exponential_squeeze (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (hn : ∀ r : Time, 0 ≤ Mechanism.psi T r)
    (θ : Time) (a b : ℝ)
    (hb : ∀ v : ℝ, 0 ≤ v → v ≤ (θ : ℝ) →
      a * v ≤ Mechanism.psi T v.toNNReal ∧ Mechanism.psi T v.toNNReal ≤ b * v)
    (t : ℝ) (ht : 0 ≤ t) :
    (θ : ℝ) * Real.exp (-b*t) ≤ u t θ ∧ u t θ ≤ (θ : ℝ) * Real.exp (-a*t) := by sorry
