-- Prove2me | Theorems.hex_91.hex_c4.Thm_Hadamard_OrderOne_summable_norm_weierstrass_E_sub_one_of_summable_inv_norm_pow
-- name    : Hadamard.OrderOne.summable_norm_weierstrass_E_sub_one_of_summable_inv_norm_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:52:42.356596+00:00
-- url     : https://prove2.me/theorems/91c4fdc7-adf7-4011-9cfc-a52a05b06211
-- title:
--   Order One: summable norm weierstrass E sub one of summable inv norm pow
-- statement:
--   **Rank-`p` analogue of `summable_norm_weierstrass_E_one_sub_one_of_summable_inv_norm_sq`.**
--
--   Under `∑ 1/‖z i‖^(p+1) < ∞`, the family `‖E_p(s/z i) - 1‖` is summable for every `s : ℂ`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/MultipliableFactors.lean#L114-L194
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/MultipliableFactors.lean#L114-L194

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne

theorem Hadamard.OrderOne.summable_norm_weierstrass_E_sub_one_of_summable_inv_norm_pow
    {ι : Type*} {z : ι → ℂ} {p : ℕ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i => (1 : ℝ) / ‖z i‖ ^ (p + 1)))
    (s : ℂ) :
    Summable (fun i : ι => ‖weierstrass_E p (s / z i) - 1‖) := by sorry
