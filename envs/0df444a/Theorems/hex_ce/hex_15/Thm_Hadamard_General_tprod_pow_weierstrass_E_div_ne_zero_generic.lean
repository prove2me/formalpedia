-- Prove2me | Theorems.hex_ce.hex_15.Thm_Hadamard_General_tprod_pow_weierstrass_E_div_ne_zero_generic
-- name    : Hadamard.General.tprod_pow_weierstrass_E_div_ne_zero_generic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:20:42.091935+00:00
-- url     : https://prove2.me/theorems/ce15181e-39de-458a-853d-3416490f48d7
-- title:
--   General: tprod pow weierstrass E div ne zero generic
-- statement:
--   **Generic non-vanishing of the iterated power form.**
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1375-L1395
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1375-L1395

import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Definitions.hex_d9.hex_c6.Def_Hadamard_General_Factorization
set_option autoImplicit false
open scoped BigOperators
open Complex Real Filter Topology
open Hadamard
open Hadamard.General

theorem Hadamard.General.tprod_pow_weierstrass_E_div_ne_zero_generic
    {ι : Type 0} [Countable ι] {z : ι → ℂ} {m : ι → ℕ} {p : ℕ}
    (hz0 : ∀ i : ι, z i ≠ 0)
    (hsum : Summable (fun i : ι => (m i : ℝ) / ‖z i‖ ^ (p + 1)))
    (x : ℂ) (hx : ∀ i : ι, x ≠ z i) :
    (∏' i : ι, weierstrass_E p (x / z i) ^ m i) ≠ 0 := by sorry
