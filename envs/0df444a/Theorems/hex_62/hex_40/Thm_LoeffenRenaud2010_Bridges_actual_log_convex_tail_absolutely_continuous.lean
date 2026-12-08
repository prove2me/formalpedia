-- Prove2me | Theorems.hex_62.hex_40.Thm_LoeffenRenaud2010_Bridges_actual_log_convex_tail_absolutely_continuous
-- name    : LoeffenRenaud2010.Bridges.actual_log_convex_tail_absolutely_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:27:38.23497+00:00
-- url     : https://prove2.me/theorems/62404da8-c280-5c16-9d03-fcf87459c58e
-- title:
--   A log-convex negative jump tail gives an absolutely continuous Lévy measure
-- statement:
--   The negative-tail distribution is Lipschitz on each compact negative interval. Their union exhausts the negative half-line.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Tactic.Ring
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_log_convex_tail_absolutely_continuous (ν : Measure ℝ) (hz : ν (Ici 0)=0)
    (hfin : ∀ t < 0, ν (Iio t) < ⊤)
    (hLog : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail ν)) :
    ν ≪ (volume : Measure ℝ) := by
  sorry
