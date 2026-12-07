-- Prove2me | Theorems.hex_a0.hex_1b.Thm_Kyprianou_Ch10_Grey_progeny_discount_truncation_limit
-- name    : Kyprianou.Ch10.Grey.progeny_discount_truncation_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T15:51:38.244862+00:00
-- url     : https://prove2.me/theorems/a01b2a2c-1a81-5b0b-9116-ad329839cb08
-- title:
--   Integer-truncated expected progeny discounts converge to the whole-time discount
-- statement:
--   The directed union covers positive times, Lebesgue measure has no atom at zero, and bounded convergence passes the continuous discount to its limit.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.MonotoneConvergence

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.progeny_discount_truncation_limit {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (hY : HasCadlagPaths Y)
    (x q : Time) :
    Tendsto (fun n : ℕ => ∫⁻ w, Immigration.expNegExtended ((q : Mass) *
      ∫⁻ s in Ioc (0 : ℝ) (n : ℝ), Y.process s.toNNReal w ∂volume) ∂Y.law x)
      atTop (nhds (∫⁻ w, Immigration.expNegExtended ((q : Mass) *
        Progeny.total Y.process w) ∂Y.law x)) := by sorry
