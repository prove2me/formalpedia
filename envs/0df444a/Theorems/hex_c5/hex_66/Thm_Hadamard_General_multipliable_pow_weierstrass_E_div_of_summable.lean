-- Prove2me | Theorems.hex_c5.hex_66.Thm_Hadamard_General_multipliable_pow_weierstrass_E_div_of_summable
-- name    : Hadamard.General.multipliable_pow_weierstrass_E_div_of_summable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:39.124586+00:00
-- url     : https://prove2.me/theorems/c566f8df-b62b-49bf-b635-f7e7265c7c1a
-- title:
--   General: multipliable pow weierstrass E div of summable
-- statement:
--   **`ZeroSetMultiplicity` wrapper**
--   for `multipliable_pow_weierstrass_E_div_generic`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1399-L1406
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1399-L1406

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

theorem Hadamard.General.multipliable_pow_weierstrass_E_div_of_summable
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum : Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)))
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) (s : ℂ) :
    Multipliable
      (fun ρ : Z.Zero => weierstrass_E p (s / Z.z ρ) ^ Z.mult ρ) := by sorry
