-- Prove2me | Theorems.hex_b8.hex_61.Thm_Kyprianou_Ch05_strictPassageClockMonotoneLevelV1
-- name    : Kyprianou.Ch05.strictPassageClockMonotoneLevelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:57:57.548932+00:00
-- url     : https://prove2.me/theorems/b86129df-2993-4d76-ad4e-254fcbef1840
-- title:
--   strictPassageClockMonotoneLevelV1
-- statement:
--   The strict passage clock increases with the spatial threshold, by reverse inclusion of the time superlevel sets.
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

theorem Kyprianou.Ch05.strictPassageClockMonotoneLevelV1
    (f : NNReal → ℝ) (hm : Monotone f) (hz : f 0 = 0)
    (r x : ℝ) (hr : 0 < r) (hrx : r ≤ x)
    (T : ℝ × (NNReal → ℝ) → ENNReal)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t})) :
    T (r,f) ≤ T (x,f) := by sorry
