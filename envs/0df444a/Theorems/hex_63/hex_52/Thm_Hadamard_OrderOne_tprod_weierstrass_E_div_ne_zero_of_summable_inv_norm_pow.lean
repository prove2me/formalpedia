-- Prove2me | Theorems.hex_63.hex_52.Thm_Hadamard_OrderOne_tprod_weierstrass_E_div_ne_zero_of_summable_inv_norm_pow
-- name    : Hadamard.OrderOne.tprod_weierstrass_E_div_ne_zero_of_summable_inv_norm_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:53:49.219814+00:00
-- url     : https://prove2.me/theorems/63523262-d452-44ac-af25-306db50c284a
-- title:
--   Order One: tprod weierstrass E div ne zero of summable inv norm pow
-- statement:
--   **Rank-`p` version**: the rank-`p` canonical product is nonzero when the evaluation
--   point is not one of the zeros. Generalizes
--   `tprod_weierstrass_E_one_div_ne_zero_of_summable_inv_norm_sq` to exponent `p+1`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LogDeriv.lean#L240-L259
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LogDeriv.lean#L240-L259

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_2d.hex_14.Def_Hadamard_OrderOne_LocallyUniformProduct
import Definitions.hex_6f.hex_14.Def_Hadamard_OrderOne_LogDeriv
set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne

theorem Hadamard.OrderOne.tprod_weierstrass_E_div_ne_zero_of_summable_inv_norm_pow
    {ι : Type*} {z : ι → ℂ} {p : ℕ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i : ι => (1 : ℝ) / ‖z i‖ ^ (p + 1)))
    (x : ℂ) (hx : ∀ i, x ≠ z i) :
    (∏' i : ι, weierstrass_E p (x / z i)) ≠ 0 := by sorry
