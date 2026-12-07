-- Prove2me | Theorems.hex_d7.hex_21.Thm_Kyprianou_Ch10_Grey_expected_dyadic_discount_lower
-- name    : Kyprianou.Ch10.Grey.expected_dyadic_discount_lower
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T17:58:02.612323+00:00
-- url     : https://prove2.me/theorems/d72102e4-1d50-5c5c-8d78-65063dd7c80d
-- title:
--   Expected finite-time discount dominates the upper limit of expected right dyadic discounts
-- statement:
--   Combine the pathwise Fatou lower bound with bounded reverse Fatou after the continuous decreasing exponential.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.expected_dyadic_discount_lower {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (hY : HasCadlagPaths Y)
    (x q : Time) (H : ℕ) :
    limsup (fun n : ℕ => ∫⁻ w, Immigration.expNegExtended ((q : Mass) *
        (ENNReal.ofReal ((2 : ℝ)^n)⁻¹ *
          ∑ i ∈ Finset.range (H*2^n), Y.process (((i+1 : ℕ) : Time)/(2 : Time)^n) w))
          ∂Y.law x) atTop ≤
      ∫⁻ w, Immigration.expNegExtended ((q : Mass) *
        ∫⁻ s in Ioc (0 : ℝ) (H : ℝ), Y.process s.toNNReal w ∂volume) ∂Y.law x := by sorry
