-- Prove2me | Theorems.hex_cb.hex_1e.Thm_Kyprianou_Ch10_Grey_averaged_mesh_discount_upper_bound
-- name    : Kyprianou.Ch10.Grey.averaged_mesh_discount_upper_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T16:47:52.814487+00:00
-- url     : https://prove2.me/theorems/cb1e47ed-b058-551a-ba46-f71b5a155d3c
-- title:
--   The exact time discount is bounded by the average shifted mesh discount
-- statement:
--   The shifted mesh sums average to the true integral, and extended Jensen compares their discounts.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.averaged_mesh_discount_upper_bound (f : ℝ → Mass) (hf : Measurable f) (q h : ℝ) (hq : 0 ≤ q)
    (hh : 0 < h) (n : ℕ) :
    Immigration.expNegExtended (ENNReal.ofReal q *
      ∫⁻ s in Ioc (0 : ℝ) ((n : ℝ)*h), f s ∂volume) ≤
      ENNReal.ofReal h⁻¹ * ∫⁻ a in Ioc (0 : ℝ) h,
        Immigration.expNegExtended (ENNReal.ofReal (q*h) *
          ∑ i ∈ Finset.range n, f (a+(i : ℝ)*h)) ∂volume := by sorry
