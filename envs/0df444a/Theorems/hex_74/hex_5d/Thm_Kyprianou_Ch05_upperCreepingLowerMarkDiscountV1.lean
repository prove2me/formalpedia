-- Prove2me | Theorems.hex_74.hex_5d.Thm_Kyprianou_Ch05_upperCreepingLowerMarkDiscountV1
-- name    : Kyprianou.Ch05.upperCreepingLowerMarkDiscountV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:58:06.391918+00:00
-- url     : https://prove2.me/theorems/745dc018-7644-44fb-8008-19048c44500f
-- title:
--   upperCreepingLowerMarkDiscountV1
-- statement:
--   For a surviving exact upper hit, the lower clock necessarily survives. The path-clock survival formula identifies its mass intersected with any measurable lower stopped mark with the corresponding discounted path integral.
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

theorem Kyprianou.Ch05.upperCreepingLowerMarkDiscountV1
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
    (K : ℝ × (NNReal → ℝ) → ENNReal)
    (hK : ∀ x f, K (x,f) = if 0 < x ∧ T (x,f) ≠ ⊤ ∧ E (f,(T (x,f)).toNNReal) = x
      then ENNReal.ofReal (Real.exp (-eta*(T (x,f)).toReal)) else 0)
    (r x : ℝ) (hr : 0 < r) (hrx : r ≤ x) (B : Set ℝ) (hB : MeasurableSet B) :
    let s := fun w => (T (r,fun t => Y t w)).toNNReal
    P {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0 ∧
      PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ B} =
      ∫⁻ w, if Y (s w) w ∈ B then K (x,fun t => Y t w) else 0 ∂P := by sorry
