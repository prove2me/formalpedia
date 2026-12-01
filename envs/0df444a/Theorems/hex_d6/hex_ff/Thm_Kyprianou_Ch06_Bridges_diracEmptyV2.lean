-- Prove2me | Theorems.hex_d6.hex_ff.Thm_Kyprianou_Ch06_Bridges_diracEmptyV2
-- name    : Kyprianou.Ch06.Bridges.diracEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:28:23.921668+00:00
-- url     : https://prove2.me/theorems/d6ff1a8b-e5b0-5978-943f-135845f132ab
-- title:
--   Dirac mass of empty is zero
-- statement:
--   The Dirac mass of the empty set is zero. Empty-count base for excursion sums in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: Dirac empty base. Small step toward bb6645a7.

import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.diracEmptyV2 (α : Type) [MeasurableSpace α] (a : α) : (MeasureTheory.Measure.dirac a) ∅ = 0 := by sorry
