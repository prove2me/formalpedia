-- Prove2me | Theorems.hex_66.hex_22.Thm_Kyprianou_Ch10_Exercise102Repair_reflected_infimum_equals_closed_supremum
-- name    : Kyprianou.Ch10.Exercise102Repair.reflected_infimum_equals_closed_supremum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T03:21:20.621666+00:00
-- url     : https://prove2.me/theorems/6622e785-94cb-5a3a-95ba-ab5bf7fd0fc3
-- title:
--   The reflected infimum gives the actual closed supremum
-- statement:
--   Reflect the path about its starting value and use the exact supremum of the negated observation set.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Definitions.hex_25.hex_03.Def_AvramDividend_Classical_Reflection

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.reflected_infimum_equals_closed_supremum {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 m}
    (R : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (X : ℝ≥0 → Ω → ℝ) (hR : ∀ t w, R.X t w = X 0 w-X t w)
    (x : ℝ) (t : ℝ≥0) (w : Ω) (h0 : X 0 w = x) :
    ENNReal.ofReal (R.X 0 w + -sInf {y : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ y = R.X s w}) =
      sSup ((fun s : ℝ≥0 => (Real.toNNReal (X s w-x) : ℝ≥0∞)) '' Iic t) := by sorry
