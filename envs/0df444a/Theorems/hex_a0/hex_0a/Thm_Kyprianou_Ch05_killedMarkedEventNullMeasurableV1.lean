-- Prove2me | Theorems.hex_a0.hex_0a.Thm_Kyprianou_Ch05_killedMarkedEventNullMeasurableV1
-- name    : Kyprianou.Ch05.killedMarkedEventNullMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:58:52.154967+00:00
-- url     : https://prove2.me/theorems/a00a2bc0-3fcb-58d0-838e-34415ac09858
-- title:
--   killedMarkedEventNullMeasurableV1
-- statement:
--   A finite killed passage event with a measurable stopped-value mark is null measurable via the universal path clock and right evaluation.
-- source:
--   Kyprianou (2006), Chapter 5, Lemma 5.10

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.killedMarkedEventNullMeasurableV1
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
      ∀ t, E (f,t) = f t)
    (x : ℝ) (hx : 0 < x) (B : Set ℝ) (hB : MeasurableSet B) :
    NullMeasurableSet {w | PassageFinite Y death x w ∧
      Y (passageFiniteTime Y death x w) w ∈ B} P := by sorry
