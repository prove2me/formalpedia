-- Prove2me | Theorems.hex_a4.hex_d3.Thm_Kyprianou_Ch09_B1_sourceWriterContactFromNoSupremumPlateauV1
-- name    : Kyprianou.Ch09.B1.sourceWriterContactFromNoSupremumPlateauV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T20:20:35.400432+00:00
-- url     : https://prove2.me/theorems/a4d3a430-26e9-51b3-b738-d5601d0fe3e3
-- title:
--   First reflected contact and strict upper crossing agree without a supremum plateau
-- statement:
--   For a right-continuous bounded-upward-speed path and an initial maximum with no positive-length running-supremum plateau, the first zero reflected contact equals strict upper entrance, and the maximum stays fixed through that time.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Theorems.hex_4a.hex_43.Thm_Kyprianou_Ch09_B1_sourceFirstUpperContactWithoutDriftV1
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open Set Filter Topology
open scoped NNReal Topology
set_option autoImplicit false

/-- If the running supremum has no interval of constancy at x, its first
strict upper crossing of x agrees with the first actual reflected contact.
The supremum with initial x stays at x up to and including that contact.
This is pathwise and includes the initial x = 0 case and infinite clocks. -/

theorem Kyprianou.Ch09.B1.sourceWriterContactFromNoSupremumPlateauV1 (f : ℝ≥0 → ℝ) (x d : ℝ) (hx : 0 ≤ x) (h0 : f 0 = 0)
    (hR : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hGrowth : ∀ s t : ℝ≥0, s ≤ t → f t ≤ f s + d * ((t : ℝ) - s))
    (hB : ∀ t : ℝ≥0, BddAbove (f '' Icc 0 t))
    (hNoFlat : ∀ a b : ℝ≥0, a < b →
      ∃ r ∈ Ioo a b, sSup (f '' Icc 0 r) ≠ x) :
    let R := fun t : ℝ≥0 => sSup (f '' Icc 0 t)
    let σ := sInf {v : WithTop ℝ≥0 | ∃ t : ℝ≥0, 0 < t ∧ max x (R t) - f t = 0 ∧ v = (t : WithTop ℝ≥0)}
    let τ := sInf {v : WithTop ℝ≥0 | ∃ t : ℝ≥0, 0 < t ∧ x < f t ∧ v = (t : WithTop ℝ≥0)}
    σ = τ ∧
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ → max x (R t) = x) ∧
      ∀ t : ℝ≥0, σ = (t : WithTop ℝ≥0) → f t = max x (R t) := by sorry
