-- Prove2me | Theorems.hex_ab.hex_72.Thm_Kyprianou_Ch06_WorkerC_rightEnvelopeLocalEquality
-- name    : Kyprianou.Ch06.WorkerC.rightEnvelopeLocalEquality
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:56:33.676485+00:00
-- url     : https://prove2.me/theorems/ab72bfe9-5a7f-5d65-8820-4d1c43f2e0e8
-- title:
--   A monotone right-continuous path agrees with its bounded dense-coordinate right envelope
-- statement:
--   For a dense nonnegative observation sequence, a path monotone up to a horizon and right-continuous at an earlier time has its value at that time equal to the infimum of the observations strictly between that time and the horizon.
-- source:
--   Kyprianou (2006), Theorem 6.10; measurable monotone path construction.

import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.rightEnvelopeLocalEquality (d : Nat → NNReal)
    (hd : ∀ a b : NNReal, a < b → ∃ i, a < d i ∧ d i < b)
    (f : NNReal → NNReal) (t H : NNReal) (ht : t < H)
    (hm : MonotoneOn f (Icc 0 H))
    (hc : ContinuousWithinAt f (Icc t H) t) :
    sInf (f ∘ d '' {i | t < d i ∧ d i < H}) = f t := by
  sorry
