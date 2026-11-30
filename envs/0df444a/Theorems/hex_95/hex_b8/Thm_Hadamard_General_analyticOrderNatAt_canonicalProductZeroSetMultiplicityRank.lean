-- Prove2me | Theorems.hex_95.hex_b8.Thm_Hadamard_General_analyticOrderNatAt_canonicalProductZeroSetMultiplicityRank
-- name    : Hadamard.General.analyticOrderNatAt_canonicalProductZeroSetMultiplicityRank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:19:56.139612+00:00
-- url     : https://prove2.me/theorems/95b888fa-eb4e-570a-94d9-de02f29c024e
-- title:
--   General: analytic Order Nat At canonical Product Zero Set Multiplicity Rank
-- statement:
--   **Multiplicity of the canonical product at each zero matches the prescribed multiplicity.**
--
--   Proof:
--   1. Rewrite to the power form `P(s) = ∏' ρ', E_p(s/Z.z ρ')^(Z.mult ρ')`.
--   2. Split off the factor at `ρ` via `Multipliable.tprod_subtype_mul_tprod_subtype_compl`:
--      `P(s) = E_p(s/Z.z ρ)^(Z.mult ρ) · Q(s)` where `Q` is the complementary
--      product over `{ρ' : Z.Zero // ρ' ≠ ρ}`.
--   3. Compute the order at `Z.z ρ` of the first factor via `analyticOrderAt_pow`
--      and `analyticOrderNatAt_weierstrass_E_div`.
--   4. Show `Q(Z.z ρ) ≠ 0` via the generic non-vanishing lemma applied to the
--      subtype.
--   5. Combine using `analyticOrderNatAt_mul`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1522-L1616
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1522-L1616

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

theorem Hadamard.General.analyticOrderNatAt_canonicalProductZeroSetMultiplicityRank
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum : Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)))
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) (ρ : Z.Zero) :
    analyticOrderNatAt (canonicalProductZeroSetMultiplicityRank Z p)
      (Z.z ρ) = Z.mult ρ := by sorry
