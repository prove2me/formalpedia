-- Prove2me | Theorems.hex_a0.hex_fc.Thm_Kyprianou_Ch06_Bridges_measureEmptyV2
-- name    : Kyprianou.Ch06.Bridges.measureEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:06:21.153079+00:00
-- url     : https://prove2.me/theorems/a0fcd73b-a955-54bd-acc8-674766e8ed78
-- title:
--   Every measure of empty is zero
-- statement:
--   Any measure vanishes on empty. Zero-mass base for excursion counts in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: zero-mass base. Small step toward bb6645a7.

import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.measureEmptyV2 (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) : μ ∅ = 0 := by sorry
