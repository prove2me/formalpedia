-- Prove2me | Theorems.hex_8a.hex_e7.Thm_Kyprianou_Ch05_strictPassageShiftHitTimeV1
-- name    : Kyprianou.Ch05.strictPassageShiftHitTimeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:52:34.299911+00:00
-- url     : https://prove2.me/theorems/8ae7716a-5f0b-5946-8fc6-b441f2d0fd3b
-- title:
--   strictPassageShiftHitTimeV1
-- statement:
--   When a shifted strictly increasing path hits the positive residual gap, the original path hits the upper level at the sum of the two times.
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

theorem Kyprianou.Ch05.strictPassageShiftHitTimeV1
    (f : NNReal → ℝ) (hf : StrictMono f) (hz : f 0 = 0)
    (r : NNReal) (x : ℝ) (hx : 0 < x) (hr : f r < x)
    (T : ℝ × (NNReal → ℝ) → ENNReal)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t})) :
    let g : NNReal → ℝ := fun u => f (r+u)-f r
    let z := x-f r
    T (z,g) ≠ ⊤ → g (T (z,g)).toNNReal = z →
    T (x,f) ≠ ⊤ ∧ f (T (x,f)).toNNReal = x ∧
      (T (x,f)).toNNReal = r+(T (z,g)).toNNReal := by sorry
