-- Prove2me | Theorems.hex_d6.hex_12.Thm_Hadamard_General_tprod_pow_weierstrass_E_split_generic
-- name    : Hadamard.General.tprod_pow_weierstrass_E_split_generic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:20:46.179026+00:00
-- url     : https://prove2.me/theorems/d6121262-f24e-49e0-a106-50235f2aed57
-- title:
--   General: tprod pow weierstrass E split generic
-- statement:
--   **Splitting lemma for the power-form Weierstrass product.**
--
--   Split off the factor at index `b`, expressing the rest as a subtype tprod.
--   Proved via `Equiv.tprod_eq` plus sigma decomposition,
--   avoiding all typeclass-explosive `Multipliable.*` operations.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1436-L1508
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1436-L1508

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

theorem Hadamard.General.tprod_pow_weierstrass_E_split_generic
    {ι : Type 0} [Countable ι] {z : ι → ℂ} {m : ι → ℕ} {p : ℕ}
    (hz0 : ∀ i : ι, z i ≠ 0)
    (hsum : Summable (fun i : ι => (m i : ℝ) / ‖z i‖ ^ (p + 1)))
    (b : ι) (s : ℂ) :
    (∏' i : ι, weierstrass_E p (s / z i) ^ m i) =
      weierstrass_E p (s / z b) ^ m b *
        (∏' i : {i : ι // i ≠ b}, weierstrass_E p (s / z i.val) ^ m i.val) := by sorry
