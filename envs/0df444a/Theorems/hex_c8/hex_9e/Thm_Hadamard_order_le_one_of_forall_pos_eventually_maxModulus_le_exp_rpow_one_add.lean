-- Prove2me | Theorems.hex_c8.hex_9e.Thm_Hadamard_order_le_one_of_forall_pos_eventually_maxModulus_le_exp_rpow_one_add
-- name    : Hadamard.order_le_one_of_forall_pos_eventually_maxModulus_le_exp_rpow_one_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:17:12.356461+00:00
-- url     : https://prove2.me/theorems/c89e6338-525b-4225-9684-c11ec151e838
-- title:
--   Hadamard: order le one of forall pos eventually max Modulus le exp rpow one add
-- statement:
--   The Hadamard construction uses the order le one of forall pos eventually max Modulus le exp rpow one add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/OrderFromMaxModulus.lean#L168-L174
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/OrderFromMaxModulus.lean#L168-L174

import Mathlib.Order.LiminfLimsup
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
set_option autoImplicit false
open Hadamard
open Complex Real Filter

theorem Hadamard.order_le_one_of_forall_pos_eventually_maxModulus_le_exp_rpow_one_add
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, maxModulus f r ≤ Real.exp (r ^ (1 + ε))) :
    order f ≤ 1 := by sorry
