-- Prove2me | Theorems.hex_ca.hex_2f.Thm_Kyprianou_Ch08_StageB_finite_positive_first_contact_in_closure
-- name    : Kyprianou.Ch08.StageB.finite_positive_first_contact_in_closure
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:37:43.430426+00:00
-- url     : https://prove2.me/theorems/ca2ff793-d7d9-5fc6-87e2-00344fd94f6e
-- title:
--   Finite first positive visit contacts the closure
-- statement:
--   For a right-continuous real path with a finite first positive-time visit to a set, the path value at the first-visit clock belongs to the closure of that set.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Filter Set Topology
open scoped NNReal Topology

/-- At any finite first positive-time visit to a set, a right-continuous
    path takes a value in its closure. The visit at the infimum itself
    need not be strict or need not have been included as a witness. -/

theorem Kyprianou.Ch08.StageB.finite_positive_first_contact_in_closure (f : ℝ≥0 → ℝ) (B : Set ℝ) (s : ℝ≥0)
    (hR : ContinuousWithinAt f (Ici s) s)
    (hT : sInf {u : WithTop ℝ≥0 | ∃ t : ℝ≥0,
      0 < t ∧ (t : WithTop ℝ≥0) = u ∧ f t ∈ B} = (s : WithTop ℝ≥0)) :
    f s ∈ closure B := by sorry
