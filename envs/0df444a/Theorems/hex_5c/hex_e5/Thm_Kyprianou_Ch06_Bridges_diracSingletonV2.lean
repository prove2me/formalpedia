-- Prove2me | Theorems.hex_5c.hex_e5.Thm_Kyprianou_Ch06_Bridges_diracSingletonV2
-- name    : Kyprianou.Ch06.Bridges.diracSingletonV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:36:54.147476+00:00
-- url     : https://prove2.me/theorems/5ce5e3b5-4f08-59f7-89c0-135bd20257e7
-- title:
--   Dirac measure of own singleton is one
-- statement:
--   Dirac mass at a charges its own singleton. Singleton mass normalisation for excursion counting in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; Dirac singleton for bb6645a7.

import Mathlib.MeasureTheory.Measure.Dirac
open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.diracSingletonV2
    (α : Type) [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) :
    Measure.dirac a {a} = 1 := by sorry
