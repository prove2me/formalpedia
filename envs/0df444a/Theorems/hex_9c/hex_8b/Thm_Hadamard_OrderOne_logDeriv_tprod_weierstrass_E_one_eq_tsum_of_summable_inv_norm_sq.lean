-- Prove2me | Theorems.hex_9c.hex_8b.Thm_Hadamard_OrderOne_logDeriv_tprod_weierstrass_E_one_eq_tsum_of_summable_inv_norm_sq
-- name    : Hadamard.OrderOne.logDeriv_tprod_weierstrass_E_one_eq_tsum_of_summable_inv_norm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:53:44.550692+00:00
-- url     : https://prove2.me/theorems/9c8b0f63-4d60-5838-a1a1-5c3e527f1a8d
-- title:
--   Order One: log Deriv tprod weierstrass E one eq tsum of summable inv norm sq
-- statement:
--   The Order One construction uses the log Deriv tprod weierstrass E one eq tsum of summable inv norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LogDeriv.lean#L261-L306
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LogDeriv.lean#L261-L306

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

theorem Hadamard.OrderOne.logDeriv_tprod_weierstrass_E_one_eq_tsum_of_summable_inv_norm_sq
    {ι : Type} {z : ι → ℂ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i : ι => (1 : ℝ) / ‖z i‖ ^ 2))
    (x : ℂ) (hx : ∀ i, x ≠ z i) :
    logDeriv (fun w : ℂ => ∏' i : ι, weierstrass_E 1 (w / z i)) x =
      ∑' i : ι, x / (z i * (x - z i)) := by sorry
