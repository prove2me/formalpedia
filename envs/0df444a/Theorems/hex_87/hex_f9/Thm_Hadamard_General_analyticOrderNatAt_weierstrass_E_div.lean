-- Prove2me | Theorems.hex_87.hex_f9.Thm_Hadamard_General_analyticOrderNatAt_weierstrass_E_div
-- name    : Hadamard.General.analyticOrderNatAt_weierstrass_E_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:18:43.87083+00:00
-- url     : https://prove2.me/theorems/87f926b5-9820-4d1a-938a-506f272fcd48
-- title:
--   General: analytic Order Nat At weierstrass E div
-- statement:
--   **`E_p(s / a)` has `analyticOrderNatAt` equal to 1 at `s = a`** (`a ≠ 0`).
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1256-L1289
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1256-L1289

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

theorem Hadamard.General.analyticOrderNatAt_weierstrass_E_div {p : ℕ} {a : ℂ} (ha : a ≠ 0) :
    analyticOrderNatAt (fun s : ℂ => weierstrass_E p (s / a)) a = 1 := by sorry
