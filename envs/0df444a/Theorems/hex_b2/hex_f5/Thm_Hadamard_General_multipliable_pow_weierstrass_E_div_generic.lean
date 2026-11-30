-- Prove2me | Theorems.hex_b2.hex_f5.Thm_Hadamard_General_multipliable_pow_weierstrass_E_div_generic
-- name    : Hadamard.General.multipliable_pow_weierstrass_E_div_generic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:19:30.098583+00:00
-- url     : https://prove2.me/theorems/b2f5094e-f121-45da-9ba9-ce7431b5baa5
-- title:
--   General: multipliable pow weierstrass E div generic
-- statement:
--   **Generic multipliability of the iterated power form.**
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1331-L1372
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1331-L1372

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

theorem Hadamard.General.multipliable_pow_weierstrass_E_div_generic
    {ι : Type 0} [Countable ι] {z : ι → ℂ} {m : ι → ℕ} {p : ℕ}
    (hz0 : ∀ i : ι, z i ≠ 0)
    (hsum : Summable (fun i : ι => (m i : ℝ) / ‖z i‖ ^ (p + 1)))
    (s : ℂ) :
    Multipliable
      (fun i : ι => weierstrass_E p (s / z i) ^ m i) := by sorry
