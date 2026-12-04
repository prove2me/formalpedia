-- Prove2me | Theorems.hex_5e.hex_d6.Thm_simpleCountMeanFromEqualWindowVoidProbabilitiesV9
-- name    : simpleCountMeanFromEqualWindowVoidProbabilitiesV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T10:32:59.130666+00:00
-- url     : https://prove2.me/theorems/5ed6f488-5f2c-565c-98db-d86959f1adb7
-- title:
--   The expected point count equals the exponential void parameter
-- statement:
--   If an equal mesh gives cell void probabilities with the same exponential rate, occupancy undercounts the actual count and eventually equals it almost surely, then the expected total point count equals the window void parameter.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Algebra.Order.LiminfLimsup
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem simpleCountMeanFromEqualWindowVoidProbabilitiesV9
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ENNReal)
    (C : (n : Nat) → Fin (n+1) → Set Ω)
    (hC : ∀ n i, MeasurableSet (C n i))
    (r : ℝ) (hr : 0 ≤ r)
    (hVoid : ∀ n i, P (C n i)ᶜ = ENNReal.ofReal (Real.exp (-r/((n:ℝ)+1))))
    (hLe : ∀ n, ∀ᵐ w ∂P, (∑ i : Fin (n+1), (C n i).indicator (fun _ => (1 : ENNReal)) w) ≤ N w)
    (hEventually : ∀ᵐ w ∂P, ∀ᶠ n in atTop,
      (∑ i : Fin (n+1), (C n i).indicator (fun _ => (1 : ENNReal)) w) = N w) :
    (∫⁻ w, N w ∂P) = ENNReal.ofReal r := by sorry
