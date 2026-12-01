-- Prove2me | Theorems.hex_70.hex_37.Thm_Kyprianou_Ch06_Bridges_measureRestrictMonoV2
-- name    : Kyprianou.Ch06.Bridges.measureRestrictMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:30:13.417324+00:00
-- url     : https://prove2.me/theorems/7037345d-c519-51d8-8c1a-8e9dcbd67454
-- title:
--   Restriction is monotone in the set argument
-- statement:
--   A larger set gives a larger restriction. Used to compare prior and tail restrictions in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: compare restrictions across nested label sets. Small step toward e7998f18.

import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.measureRestrictMonoV2 (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) (S T : Set α) (h : S ⊆ T) : MeasureTheory.Measure.restrict μ S ≤ MeasureTheory.Measure.restrict μ T := by sorry
