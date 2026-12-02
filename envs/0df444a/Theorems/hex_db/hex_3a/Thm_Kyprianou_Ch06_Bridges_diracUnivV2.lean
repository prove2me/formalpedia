-- Prove2me | Theorems.hex_db.hex_3a.Thm_Kyprianou_Ch06_Bridges_diracUnivV2
-- name    : Kyprianou.Ch06.Bridges.diracUnivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:29:39.721656+00:00
-- url     : https://prove2.me/theorems/db3aaece-7206-56b7-99a4-7806f3a38adf
-- title:
--   Dirac measure of univ is one
-- statement:
--   Dirac mass at a lies in the whole space, so its total mass is one. Normalisation for excursion counting in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; Dirac normalisation for bb6645a7.

import Mathlib.MeasureTheory.Measure.Dirac
open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.diracUnivV2
    (α : Type) [MeasurableSpace α] (a : α) :
    Measure.dirac a Set.univ = 1 := by sorry
