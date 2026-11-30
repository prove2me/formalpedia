-- Prove2me | Theorems.hex_63.hex_a0.Thm_Hadamard_General_canonicalProductZeroSetMultiplicityRank_eq_tprod_pow
-- name    : Hadamard.General.canonicalProductZeroSetMultiplicityRank_eq_tprod_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:19:18.985212+00:00
-- url     : https://prove2.me/theorems/63a01550-137c-5210-9330-ad7ecdbfe6c7
-- title:
--   General: canonical Product Zero Set Multiplicity Rank eq tprod pow
-- statement:
--   **Power-form rewrite of the canonical product.**
--
--   Specialization of `tprod_sigma_weierstrass_E_eq_tprod_pow_generic` to a
--   `ZeroSetMultiplicity`. Provides the textbook form
--   `P(s) = ∏' ρ, E_p(s/Z.z ρ)^(Z.mult ρ)`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1296-L1307
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1296-L1307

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

theorem Hadamard.General.canonicalProductZeroSetMultiplicityRank_eq_tprod_pow
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum :
      Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)))
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) (s : ℂ) :
    canonicalProductZeroSetMultiplicityRank Z p s =
      ∏' ρ : Z.Zero, weierstrass_E p (s / Z.z ρ) ^ Z.mult ρ := by sorry
