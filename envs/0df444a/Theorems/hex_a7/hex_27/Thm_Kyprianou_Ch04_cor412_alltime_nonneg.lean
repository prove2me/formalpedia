-- Prove2me | Theorems.hex_a7.hex_27.Thm_Kyprianou_Ch04_cor412_alltime_nonneg
-- name    : Kyprianou.Ch04.cor412_alltime_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-26T07:37:51.206362+00:00
-- url     : https://prove2.me/theorems/a727c525-5be0-5c47-96cd-767ce16303a1
-- title:
--   All-time negative infimum extended by zero is nonnegative
-- statement:
--   All-time negative infimum extended by zero is nonnegative.
-- source:
--   Kyprianou (2006), Chapter 4, Corollary 4.12.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_d1.hex_1a.Thm_AvramDividend_Classical_levy_running_infimum_measurable
import Theorems.hex_4c.hex_2c.Thm_Kyprianou_Ch04_pathRunningInfimumLimit
import Theorems.hex_15.hex_50.Thm_Kyprianou_Ch04_infimumLimitSupport
open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.cor412_alltime_nonneg
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (L : SpectrallyNegativeLevy P F) :
    let B : Set Ω := {w | BddBelow (range (fun t : NNReal => L.X t w))}
    let D : Ω → ℝ := B.indicator (fun w => -sInf (range (fun t => L.X t w)))
    ∀ w, 0 ≤ D w := by sorry
