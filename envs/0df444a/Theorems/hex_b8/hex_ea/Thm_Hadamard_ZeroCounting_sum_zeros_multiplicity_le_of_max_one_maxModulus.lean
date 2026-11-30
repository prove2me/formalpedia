-- Prove2me | Theorems.hex_b8.hex_ea.Thm_Hadamard_ZeroCounting_sum_zeros_multiplicity_le_of_max_one_maxModulus
-- name    : Hadamard.ZeroCounting.sum_zeros_multiplicity_le_of_max_one_maxModulus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:58:57.709722+00:00
-- url     : https://prove2.me/theorems/b8eaeef5-d3b8-4671-8589-d41997b14a1e
-- title:
--   Zero Counting: sum zeros multiplicity le of max one max Modulus
-- statement:
--   Jensen-style bound on the sum of divisor weights in the disk `‖u‖ ≤ R/2`.
--
--   This is the multiplicity-aware analogue of `card_zeros_le_of_max_one_maxModulus`.
--
--   The LHS is `∑_{u : ‖u‖ ≤ R/2} ord_u(f)` where `ord_u(f)` is the (nonnegative) divisor value.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/ZeroCounting.lean#L648-L881
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/ZeroCounting.lean#L648-L881

import Mathlib.Analysis.Complex.JensenFormula
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_9e.hex_4c.Def_Hadamard_ZeroCounting
set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators
open Hadamard
open Hadamard.ZeroCounting
open Metric MeromorphicOn

theorem Hadamard.ZeroCounting.sum_zeros_multiplicity_le_of_max_one_maxModulus (f : ℂ → ℂ) {R : ℝ} (hR : 0 < R)
    (hf_entire : Differentiable ℂ f) (hf0 : f 0 ≠ 0) :
    (∑ᶠ u : ℂ,
        if ‖u‖ ≤ R / 2 then
          ((MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|) u : ℤ) : ℝ)
        else 0)
      ≤ (Real.log (max 1 (maxModulus f R)) - Real.log ‖f 0‖) / Real.log 2 := by sorry
