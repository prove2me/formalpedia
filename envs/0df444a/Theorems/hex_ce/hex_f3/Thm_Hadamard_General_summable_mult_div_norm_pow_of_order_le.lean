-- Prove2me | Theorems.hex_ce.hex_f3.Thm_Hadamard_General_summable_mult_div_norm_pow_of_order_le
-- name    : Hadamard.General.summable_mult_div_norm_pow_of_order_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:46:47.216249+00:00
-- url     : https://prove2.me/theorems/cef37523-8ab3-5dc3-9e61-d86b4a638a87
-- title:
--   General: summable mult div norm pow of order le
-- statement:
--   **Step 1: Summability at exponent `p+1` from `order f ≤ lam` with `p = ⌊lam⌋₊`.**
--
--   Thin wrapper around the library lemma
--   `Hadamard.OrderOne.summable_analyticOrderNatAt_div_norm_pow_of_order_le`
--   that converts from `analyticOrderNatAt f` weights to `Z.mult` weights via
--   `h_mult`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L305-L325
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L305-L325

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

theorem Hadamard.General.summable_mult_div_norm_pow_of_order_le
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f)
    {lam : ℝ} (hlam_nonneg : 0 ≤ lam) (hf_order_le : order f ≤ lam)
    (Z : ZeroSetMultiplicity f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_mult : ∀ ρ : Z.Zero, analyticOrderNatAt f (Z.z ρ) = Z.mult ρ) :
    Summable (fun ρ : Z.Zero =>
      (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (Nat.floor lam + 1)) := by sorry
