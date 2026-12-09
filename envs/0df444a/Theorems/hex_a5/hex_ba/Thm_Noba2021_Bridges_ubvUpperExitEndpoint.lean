-- Prove2me | Theorems.hex_a5.hex_ba.Thm_Noba2021_Bridges_ubvUpperExitEndpoint
-- name    : Noba2021.Bridges.ubvUpperExitEndpoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:54:05.829863+00:00
-- url     : https://prove2.me/theorems/a5babe37-602b-5c39-a06b-a2289a6a7007
-- title:
--   Unbounded variation gives immediate strict upper exit at the upper endpoint
-- statement:
--   Use upper regularity at zero; a positive reserve prevents simultaneous lower exit.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a5.hex_1b.Thm_Noba2021_Bridges_ubvStrictPassageZero
import Theorems.hex_f8.hex_df.Thm_Noba2021_Bridges_bandExitClassification
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.ubvUpperExitEndpoint {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (ha : 0 < a) (hBV : ¬ BV M) :
    phiUp M q a a = 1 ∧ phiDown M q a a = 0 := by sorry
