-- Prove2me | Theorems.hex_74.hex_cc.Thm_Kyprianou_Ch05_densityTruncatedRatioAtInfinity
-- name    : Kyprianou.Ch05.densityTruncatedRatioAtInfinity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:39:35.677395+00:00
-- url     : https://prove2.me/theorems/74cca8ba-a763-5cda-a4b6-84b3865a27f1
-- title:
--   A fixed initial truncation preserves the regular variation ratio at infinity.
-- statement:
--   A fixed initial truncation preserves the regular variation ratio at infinity.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Basic
open MeasureTheory Filter Set
set_option autoImplicit false

theorem Kyprianou.Ch05.densityTruncatedRatioAtInfinity (u : Real → Real) (A y p : Real) (hy : 0 < y)
    (h : Tendsto (fun x : Real => u (x*y)/u x) atTop (nhds (y^p))) :
    Tendsto (fun x : Real =>
      (Ioi A).indicator u (x*y)/((Ioi A).indicator u x)) atTop (nhds (y^p)) := by sorry
