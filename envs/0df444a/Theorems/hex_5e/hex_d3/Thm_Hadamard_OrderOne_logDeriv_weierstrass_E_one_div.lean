-- Prove2me | Theorems.hex_5e.hex_d3.Thm_Hadamard_OrderOne_logDeriv_weierstrass_E_one_div
-- name    : Hadamard.OrderOne.logDeriv_weierstrass_E_one_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:39:38.754593+00:00
-- url     : https://prove2.me/theorems/5ed34358-5008-44b8-bf5d-52a447428183
-- title:
--   Order One: log Deriv weierstrass E one div
-- statement:
--   The Order One construction uses the log Deriv weierstrass E one div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LogDeriv.lean#L50-L128
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LogDeriv.lean#L50-L128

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

theorem Hadamard.OrderOne.logDeriv_weierstrass_E_one_div {a x : ℂ} (ha : a ≠ 0) (hx : x ≠ a) :
    logDeriv (fun w : ℂ => weierstrass_E 1 (w / a)) x = x / (a * (x - a)) := by sorry
