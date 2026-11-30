-- Prove2me | Theorems.hex_d5.hex_a4.Thm_Kyprianou_Ch05_strictPassageBackwardWindowLimitV1
-- name    : Kyprianou.Ch05.strictPassageBackwardWindowLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:09:04.991507+00:00
-- url     : https://prove2.me/theorems/d5a46a67-9e3d-4500-aab5-a2fbf5c9aad6
-- title:
--   strictPassageBackwardWindowLimitV1
-- statement:
--   If every backward window below x is visited before death, the finite passage clock precedes death (excluding ties) and its left limit is exactly x.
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

theorem Kyprianou.Ch05.strictPassageBackwardWindowLimitV1
    (f : NNReal → ℝ) (hf : StrictMono f) (hz : f 0 = 0)
    (hr : ∀ t : NNReal, ContinuousWithinAt f (Ici t) t)
    (x : ℝ) (hx : 0 < x) (T e : ENNReal)
    (hT : T = sInf ((fun t : NNReal => (t : ENNReal)) '' {t : NNReal | 0 < t ∧ x < f t}))
    (hfin : T ≠ ⊤) (htie : T ≠ e)
    (h : ∀ r : ℝ, 0 < r → r < x →
      ∃ s : NNReal, (s : ENNReal) < e ∧ r ≤ f s ∧ f s < x) :
    T < e ∧ Function.leftLim f T.toNNReal = x := by sorry
