-- Prove2me | Theorems.hex_ad.hex_a4.Thm_Hadamard_OrderOne_weierstrass_E_div_ne_zero
-- name    : Hadamard.OrderOne.weierstrass_E_div_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:07:43.193483+00:00
-- url     : https://prove2.me/theorems/ada437fe-9c92-4e19-a47e-4d7af9270eb3
-- title:
--   Order One: weierstrass E div ne zero
-- statement:
--   **Rank-`p` version**: `weierstrass_E p (x / a) ≠ 0` whenever `a ≠ 0` and `x ≠ a`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LogDeriv.lean#L230-L235
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LogDeriv.lean#L230-L235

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

theorem Hadamard.OrderOne.weierstrass_E_div_ne_zero (p : ℕ) {a x : ℂ} (ha : a ≠ 0) (hx : x ≠ a) :
    weierstrass_E p (x / a) ≠ 0 := by sorry
