-- Prove2me | Theorems.hex_b7.hex_c0.Thm_Hadamard_OrderOne_logDeriv_tprod_weierstrass_E_one_eq_tsum_of_summable_mul_inv_norm_sq
-- name    : Hadamard.OrderOne.logDeriv_tprod_weierstrass_E_one_eq_tsum_of_summable_mul_inv_norm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:41:35.769647+00:00
-- url     : https://prove2.me/theorems/b7c0360c-ec5c-5419-ba92-6cc40d656cc3
-- title:
--   Order One: log Deriv tprod weierstrass E one eq tsum of summable mul inv norm sq
-- statement:
--   The Order One construction uses the log Deriv tprod weierstrass E one eq tsum of summable mul inv norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LogDerivMultiplicity.lean#L73-L117
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LogDerivMultiplicity.lean#L73-L117

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Definitions.hex_6f.hex_14.Def_Hadamard_OrderOne_LogDeriv
import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne

theorem Hadamard.OrderOne.logDeriv_tprod_weierstrass_E_one_eq_tsum_of_summable_mul_inv_norm_sq
    {ι : Type} {z : ι → ℂ} {m : ι → ℕ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i : ι => (m i : ℝ) / ‖z i‖ ^ 2))
    (x : ℂ) (hx : ∀ i, x ≠ z i) :
    logDeriv
        (fun w : ℂ => ∏' j : WithMultiplicity ι m, weierstrass_E 1 (w / z j.1)) x =
      ∑' i : ι, (m i : ℂ) * (x / (z i * (x - z i))) := by sorry
