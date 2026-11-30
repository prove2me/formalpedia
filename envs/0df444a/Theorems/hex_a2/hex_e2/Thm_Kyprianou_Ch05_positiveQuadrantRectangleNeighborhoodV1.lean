-- Prove2me | Theorems.hex_a2.hex_e2.Thm_Kyprianou_Ch05_positiveQuadrantRectangleNeighborhoodV1
-- name    : Kyprianou.Ch05.positiveQuadrantRectangleNeighborhoodV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:39:26.762549+00:00
-- url     : https://prove2.me/theorems/a2e29be1-eff9-46ab-af8e-3cabd1721775
-- title:
--   Positive quadrant rectangles form a local neighbourhood basis
-- statement:
--   Each point of an open set within the strictly positive quadrant lies inside a positive half-open rectangle that is a neighbourhood of the point and is contained in that set.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveQuadrantRectangleNeighborhoodV1
    (G : Set (Real × Real)) (hG : IsOpen G) (z : Real × Real)
    (hz : z ∈ G ∩ (Ioi (0 : Real) ×ˢ Ioi (0 : Real))) :
    ∃ a A b B : Real, 0 < a ∧ a < A ∧ 0 < b ∧ b < B ∧
      (Ioc a A ×ˢ Ioc b B) ∈ nhds z ∧
      Ioc a A ×ˢ Ioc b B ⊆ G ∩ (Ioi 0 ×ˢ Ioi 0) := by sorry
