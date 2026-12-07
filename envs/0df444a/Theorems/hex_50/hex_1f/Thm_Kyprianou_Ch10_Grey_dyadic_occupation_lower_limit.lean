-- Prove2me | Theorems.hex_50.hex_1f.Thm_Kyprianou_Ch10_Grey_dyadic_occupation_lower_limit
-- name    : Kyprianou.Ch10.Grey.dyadic_occupation_lower_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T17:06:00.716662+00:00
-- url     : https://prove2.me/theorems/501f0ed5-04f8-5579-b846-060ca1ae7a42
-- title:
--   Right dyadic sums give a lower-limit bound for finite occupation
-- statement:
--   Encode each sum by its right-ceiling step function and apply Fatou using right continuity on the entire nonnegative path.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Function.Floor

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.dyadic_occupation_lower_limit (F : Time → Mass) (hRC : ∀ s : Time,
    Tendsto F (nhdsWithin s (Ici s)) (nhds (F s))) (H : ℕ) :
    (∫⁻ s in Ioc (0 : ℝ) (H : ℝ), F s.toNNReal ∂volume) ≤
      liminf (fun n : ℕ =>
        ENNReal.ofReal ((2 : ℝ)^n)⁻¹ *
          ∑ i ∈ Finset.range (H*2^n), F (((i+1 : ℕ) : Time)/(2 : Time)^n)) atTop := by sorry
