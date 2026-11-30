-- Prove2me | Theorems.hex_b7.hex_b9.Thm_Hadamard_General_summable_inv_norm_pow_zWithMultiplicity
-- name    : Hadamard.General.summable_inv_norm_pow_zWithMultiplicity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:44:39.656509+00:00
-- url     : https://prove2.me/theorems/b7b9b25f-8690-44cd-b04a-7b8ebee39374
-- title:
--   General: summable inv norm pow z With Multiplicity
-- statement:
--   **Summability of `1/‖zWithMultiplicity i‖^(p+1)` over the sigma index type.**
--
--   This is the bridge between the multiplicity-weighted summability hypothesis
--   `Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1))` (weighted
--   over distinct zeros) and the library-level hypothesis
--   `Summable (fun i : Z.ZeroWithMultiplicity => 1 / ‖Z.zWithMultiplicity i‖ ^ (p + 1))`
--   (over the repeating sigma index).
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1085-L1111
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1085-L1111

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

theorem Hadamard.General.summable_inv_norm_pow_zWithMultiplicity
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum : Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1))) :
    Summable
      (fun i : Z.ZeroWithMultiplicity =>
        (1 : ℝ) / ‖Z.zWithMultiplicity i‖ ^ (p + 1)) := by sorry
