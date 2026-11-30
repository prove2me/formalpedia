-- Prove2me | Theorems.hex_6c.hex_22.Thm_Kyprianou_Ch05_discountedMarkedRestartIntegralV1
-- name    : Kyprianou.Ch05.discountedMarkedRestartIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:58:14.869965+00:00
-- url     : https://prove2.me/theorems/6c22b828-3fb6-4925-acd2-db004fb55dd8
-- title:
--   discountedMarkedRestartIntegralV1
-- statement:
--   The stopped mark product law and pointwise discounted restart factorisation convert an upper creeping weight on marked lower crossings into the expected residual-gap creeping probability.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.discountedMarkedRestartIntegralV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (hStrict : ∀ᵐ w ∂P, StrictMono (fun t => Y t w))
    (T : ℝ × (NNReal → ℝ) → ENNReal) (hTm : Measurable T)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (E : (NNReal → ℝ) × NNReal → ℝ)
    (hE : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) → ∀ t, E (f,t) = f t)
    (K : ℝ × (NNReal → ℝ) → ENNReal) (hKm : Measurable K)
    (hK : ∀ x f, K (x,f) = if 0 < x ∧ T (x,f) ≠ ⊤ ∧ E (f,(T (x,f)).toNNReal) = x
      then ENNReal.ofReal (Real.exp (-eta*(T (x,f)).toReal)) else 0)
    (hKI : ∀ x : ℝ, 0 < x → (∫⁻ f, K (x,f) ∂(P.map (fun w t => Y t w))) =
      ENNReal.ofReal (creepingProbability P Y death x))
    (r x : ℝ) (hr : 0 < r) (hrx : r ≤ x)
    (B : Set ℝ) (hB : MeasurableSet B) (hBx : B ⊆ Iio x)
    (hfin : ∀ᵐ w ∂P, T (r,fun t => Y t w) ≠ ⊤) :
    let s := fun w => (T (r,fun t => Y t w)).toNNReal
    (∫⁻ w, if Y (s w) w ∈ B then K (x,fun t => Y t w) else 0 ∂P) =
    ∫⁻ w, if Y (s w) w ∈ B then ENNReal.ofReal (Real.exp (-eta*(s w : ℝ))) *
      ENNReal.ofReal (creepingProbability P Y death (x-Y (s w) w)) else 0 ∂P := by sorry
