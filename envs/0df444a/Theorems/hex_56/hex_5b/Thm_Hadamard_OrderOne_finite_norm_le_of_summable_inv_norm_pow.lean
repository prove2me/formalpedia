-- Prove2me | Theorems.hex_56.hex_5b.Thm_Hadamard_OrderOne_finite_norm_le_of_summable_inv_norm_pow
-- name    : Hadamard.OrderOne.finite_norm_le_of_summable_inv_norm_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:07:04.38869+00:00
-- url     : https://prove2.me/theorems/565b2973-6767-4d0b-bc57-d1496ed58061
-- title:
--   Order One: finite norm le of summable inv norm pow
-- statement:
--   **General-exponent finiteness.**
--
--   The `exponent ≥ 1` analogue of `finite_norm_le_of_summable_inv_norm_sq`:
--   given `∑ 1/‖z i‖^(p+1) < ∞` (for `p : ℕ`) and all `z i ≠ 0`, only finitely
--   many `i` have `‖z i‖ ≤ R`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/CofiniteControl.lean#L58-L84
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/CofiniteControl.lean#L58-L84

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
set_option autoImplicit false
open Filter
open Hadamard
open Hadamard.OrderOne

theorem Hadamard.OrderOne.finite_norm_le_of_summable_inv_norm_pow {ι : Type*} {z : ι → ℂ} {p : ℕ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i : ι => (1 : ℝ) / ‖z i‖ ^ (p + 1)))
    {R : ℝ} (hR : 0 < R) :
    ({i : ι | ‖z i‖ ≤ R} : Set ι).Finite := by sorry
