-- Prove2me | Theorems.hex_a7.hex_aa.Thm_Kyprianou_Ch05_killedMarkedPassageOriginalDiscountV1
-- name    : Kyprianou.Ch05.killedMarkedPassageOriginalDiscountV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:41:41.285502+00:00
-- url     : https://prove2.me/theorems/a7aa4f71-2221-49a8-b45e-ea3b28a591a9
-- title:
--   killedMarkedPassageOriginalDiscountV1
-- statement:
--   The marked killed-passage mass equals the pathwise discount integral on the original space when the un-killed lower passage is almost surely finite.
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

theorem Kyprianou.Ch05.killedMarkedPassageOriginalDiscountV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (T : ℝ × (NNReal → ℝ) → ENNReal) (hTm : Measurable T)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (E : (NNReal → ℝ) × NNReal → ℝ) (hEm : Measurable E)
    (hE : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) → ∀ t, E (f,t) = f t)
    (r : ℝ) (hr : 0 < r) (B : Set ℝ) (hB : MeasurableSet B)
    (hfin : ∀ᵐ w ∂P, T (r,fun t => Y t w) ≠ ⊤) :
    let s := fun w => (T (r,fun t => Y t w)).toNNReal
    P {w | PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ B} =
      ∫⁻ w, if Y (s w) w ∈ B then ENNReal.ofReal (Real.exp (-eta*(s w : ℝ))) else 0 ∂P := by sorry
