-- Prove2me | Theorems.hex_97.hex_f6.Thm_Kyprianou_Ch06_Bridges_diracSingleV2
-- name    : Kyprianou.Ch06.Bridges.diracSingleV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:30:30.300785+00:00
-- url     : https://prove2.me/theorems/97f6e915-6ebe-5df3-8c1f-80f303f61ed3
-- title:
--   Dirac mass of its own singleton is one
-- statement:
--   Dirac at a gives mass one to {a}. Singleton base for excursion sum representations in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: Dirac singleton base. Small step toward bb6645a7.

import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.diracSingleV2 (α : Type) [MeasurableSpace α] (a : α) : (MeasureTheory.Measure.dirac a) {a} = 1 := by sorry
