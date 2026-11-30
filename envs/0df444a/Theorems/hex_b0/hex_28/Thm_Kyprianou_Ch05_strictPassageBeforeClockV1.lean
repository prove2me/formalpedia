-- Prove2me | Theorems.hex_b0.hex_28.Thm_Kyprianou_Ch05_strictPassageBeforeClockV1
-- name    : Kyprianou.Ch05.strictPassageBeforeClockV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:08:46.191557+00:00
-- url     : https://prove2.me/theorems/b02863d9-d9d7-575f-b70c-67f58f557101
-- title:
--   strictPassageBeforeClockV1
-- statement:
--   Strict monotonicity and the exact-hit clock lemma imply that every time strictly before the strict passage clock has value strictly below the barrier.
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

theorem Kyprianou.Ch05.strictPassageBeforeClockV1
    (f : NNReal → ℝ) (hf : StrictMono f) (hz : f 0 = 0)
    (x : ℝ) (hx : 0 < x) (T : ENNReal)
    (hT : T = sInf ((fun t : NNReal => (t : ENNReal)) '' {t : NNReal | 0 < t ∧ x < f t}))
    (s : NNReal) (hs : (s : ENNReal) < T) : f s < x := by sorry
