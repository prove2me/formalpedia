-- Prove2me | Theorems.hex_db.hex_55.Thm_Hadamard_OrderOne_weierstrass_E_one_ne_zero
-- name    : Hadamard.OrderOne.weierstrass_E_one_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:07:08.457354+00:00
-- url     : https://prove2.me/theorems/db55cbbc-844b-4fc5-8f57-7f497305aa18
-- title:
--   Order One: weierstrass E one ne zero
-- statement:
--   The Order One construction uses the weierstrass E one ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LogDeriv.lean#L39-L41
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LogDeriv.lean#L39-L41

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_2d.hex_14.Def_Hadamard_OrderOne_LocallyUniformProduct
import Definitions.hex_6f.hex_14.Def_Hadamard_OrderOne_LogDeriv
import Theorems.hex_68.hex_eb.Thm_Hadamard_weierstrass_E_one_ne_zero

set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne

theorem Hadamard.OrderOne.weierstrass_E_one_ne_zero (w : ℂ) (hw : w ≠ 1) : weierstrass_E 1 w ≠ 0 := by sorry
