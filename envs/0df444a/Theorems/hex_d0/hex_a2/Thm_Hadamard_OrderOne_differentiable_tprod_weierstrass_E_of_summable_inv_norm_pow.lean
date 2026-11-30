-- Prove2me | Theorems.hex_d0.hex_a2.Thm_Hadamard_OrderOne_differentiable_tprod_weierstrass_E_of_summable_inv_norm_pow
-- name    : Hadamard.OrderOne.differentiable_tprod_weierstrass_E_of_summable_inv_norm_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:52:33.751794+00:00
-- url     : https://prove2.me/theorems/d0a26c44-dfac-4329-be3b-ebadf3ea27c7
-- title:
--   Order One: differentiable tprod weierstrass E of summable inv norm pow
-- statement:
--   **Entire rank-`p` canonical product.** The `Differentiable` (globally) form.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LocallyUniformProduct.lean#L277-L288
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LocallyUniformProduct.lean#L277-L288

import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Definitions.hex_2d.hex_14.Def_Hadamard_OrderOne_LocallyUniformProduct
set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne

theorem Hadamard.OrderOne.differentiable_tprod_weierstrass_E_of_summable_inv_norm_pow
    {ι : Type*} {z : ι → ℂ} {p : ℕ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i : ι => (1 : ℝ) / ‖z i‖ ^ (p + 1))) :
    Differentiable ℂ (fun w : ℂ => ∏' i : ι, weierstrass_E p (w / z i)) := by sorry
