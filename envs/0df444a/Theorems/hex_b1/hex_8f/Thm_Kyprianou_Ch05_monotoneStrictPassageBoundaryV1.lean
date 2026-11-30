-- Prove2me | Theorems.hex_b1.hex_8f.Thm_Kyprianou_Ch05_monotoneStrictPassageBoundaryV1
-- name    : Kyprianou.Ch05.monotoneStrictPassageBoundaryV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:41:33.591826+00:00
-- url     : https://prove2.me/theorems/b18f6277-36c9-4864-827c-f2fad6a3dc9b
-- title:
--   monotoneStrictPassageBoundaryV1
-- statement:
--   At a finite strict passage, right continuity gives the post-passage value at least the barrier. All earlier values lie below the barrier, so the left limit belongs to the interval from zero to the barrier.
-- source:
--   Kyprianou (2006), Chapter 5, Lemma 5.10

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.monotoneStrictPassageBoundaryV1
    (f : NNReal → ℝ) (hm : Monotone f) (hz : f 0 = 0)
    (hr : ∀ t : NNReal, ContinuousWithinAt f (Ici t) t)
    (x : ℝ) (hx : 0 < x) (T : ENNReal)
    (hT : T = sInf ((fun t : NNReal => (t : ENNReal)) ''
      {t : NNReal | 0 < t ∧ x < f t})) (hfin : T ≠ ⊤) :
    0 < T.toNNReal ∧ x ≤ f T.toNNReal ∧
      Function.leftLim f T.toNNReal ∈ Icc 0 x := by sorry
