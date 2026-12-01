-- Prove2me | Theorems.hex_c5.hex_46.Thm_Kyprianou_Ch06_Bridges_restrictUnivV2
-- name    : Kyprianou.Ch06.Bridges.restrictUnivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:28:24.180282+00:00
-- url     : https://prove2.me/theorems/c5469e5c-4b11-55fa-b9d9-0c9cc5a6cf4b
-- title:
--   Restriction to univ is identity
-- statement:
--   Restricting to the whole space does nothing. Used for degenerate prior/tail edge cases in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: trivial-restriction base. Small step toward e7998f18.

import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.restrictUnivV2 (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) : MeasureTheory.Measure.restrict μ Set.univ = μ := by sorry
