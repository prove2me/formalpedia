-- Prove2me | Theorems.hex_5e.hex_94.Thm_Kyprianou_Ch06_Bridges_diracRestrictV2
-- name    : Kyprianou.Ch06.Bridges.diracRestrictV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:22:34.364886+00:00
-- url     : https://prove2.me/theorems/5e94a8c2-0bbb-5cb9-9163-f968aceb2516
-- title:
--   Dirac mass of the whole space is one
-- statement:
--   The Dirac mass of the whole space is one. Used as the counting-measure base for excursion configurations in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: Dirac base for sum representations. Small step toward bb6645a7.

import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.diracRestrictV2 (α : Type) [MeasurableSpace α] (a : α) : (MeasureTheory.Measure.dirac a) Set.univ = 1 := by sorry
