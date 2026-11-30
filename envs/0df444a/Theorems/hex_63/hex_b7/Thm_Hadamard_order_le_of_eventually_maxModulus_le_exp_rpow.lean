-- Prove2me | Theorems.hex_63.hex_b7.Thm_Hadamard_order_le_of_eventually_maxModulus_le_exp_rpow
-- name    : Hadamard.order_le_of_eventually_maxModulus_le_exp_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:17:08.937475+00:00
-- url     : https://prove2.me/theorems/63b769b9-50fc-4acf-b08f-2cd16236dc05
-- title:
--   Hadamard: order le of eventually max Modulus le exp rpow
-- statement:
--   The Hadamard construction uses the order le of eventually max Modulus le exp rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/OrderFromMaxModulus.lean#L112-L144
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/OrderFromMaxModulus.lean#L112-L144

import Mathlib.Order.LiminfLimsup
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
set_option autoImplicit false
open Hadamard
open Complex Real Filter

theorem Hadamard.order_le_of_eventually_maxModulus_le_exp_rpow
    (f : ℂ → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hf : Differentiable ℂ f)
    (h : ∀ᶠ r : ℝ in atTop, maxModulus f r ≤ Real.exp (r ^ ρ)) :
    order f ≤ ρ := by sorry
