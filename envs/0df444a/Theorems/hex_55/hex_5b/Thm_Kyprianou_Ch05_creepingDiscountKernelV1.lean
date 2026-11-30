-- Prove2me | Theorems.hex_55.hex_5b.Thm_Kyprianou_Ch05_creepingDiscountKernelV1
-- name    : Kyprianou.Ch05.creepingDiscountKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:52:50.876343+00:00
-- url     : https://prove2.me/theorems/555b52ba-ebcf-4227-8623-ddc81761c80a
-- title:
--   creepingDiscountKernelV1
-- statement:
--   The joint positive-level exact-hitting discount kernel is measurable and integrates to the killed creeping probability.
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

theorem Kyprianou.Ch05.creepingDiscountKernelV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (T : ℝ × (NNReal → ℝ) → ENNReal) (hTm : Measurable T)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (E : (NNReal → ℝ) × NNReal → ℝ) (hEm : Measurable E)
    (hE : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
      ∀ t, E (f,t) = f t) :
    ∃ K : ℝ × (NNReal → ℝ) → ENNReal, Measurable K ∧
      (∀ x f, K (x,f) = if 0 < x ∧ T (x,f) ≠ ⊤ ∧ E (f,(T (x,f)).toNNReal) = x
        then ENNReal.ofReal (Real.exp (-eta*(T (x,f)).toReal)) else 0) ∧
      (∀ x : ℝ, 0 < x → (∫⁻ f, K (x,f) ∂(P.map (fun w t => Y t w))) =
        ENNReal.ofReal (creepingProbability P Y death x)) := by sorry
