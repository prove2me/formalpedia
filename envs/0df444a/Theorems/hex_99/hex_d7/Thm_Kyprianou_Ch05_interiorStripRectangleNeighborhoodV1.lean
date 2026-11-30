-- Prove2me | Theorems.hex_99.hex_d7.Thm_Kyprianou_Ch05_interiorStripRectangleNeighborhoodV1
-- name    : Kyprianou.Ch05.interiorStripRectangleNeighborhoodV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:37:05.641568+00:00
-- url     : https://prove2.me/theorems/99d7293e-74af-4b62-ad00-d5dca0cb0bd2
-- title:
--   Positive interior-strip rectangles form a local neighbourhood basis
-- statement:
--   Positive interior-strip rectangles form a local neighbourhood basis
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.interiorStripRectangleNeighborhoodV1 (G : Set (Real × Real)) (hG : IsOpen G) (z : Real × Real)
    (hz : z ∈ G ∩ (Ioi (0 : Real) ×ˢ Ioo (0 : Real) 1)) :
    ∃ a A b B : Real, 0 < a ∧ a < A ∧ 0 < b ∧ b < B ∧ B < 1 ∧
      (Ioc a A ×ˢ Ico b B) ∈ nhds z ∧
      Ioc a A ×ˢ Ico b B ⊆ G ∩ (Ioi 0 ×ˢ Ioo 0 1) := by sorry
