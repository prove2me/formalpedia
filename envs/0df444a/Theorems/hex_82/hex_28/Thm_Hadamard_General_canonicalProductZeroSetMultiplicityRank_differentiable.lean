-- Prove2me | Theorems.hex_82.hex_28.Thm_Hadamard_General_canonicalProductZeroSetMultiplicityRank_differentiable
-- name    : Hadamard.General.canonicalProductZeroSetMultiplicityRank_differentiable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:18:18.081862+00:00
-- url     : https://prove2.me/theorems/82280a0c-bc4c-4b17-b81d-fee6c9367038
-- title:
--   General: canonical Product Zero Set Multiplicity Rank differentiable
-- statement:
--   **Rank-`p` canonical product is entire.**
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1114-L1131
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1114-L1131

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

theorem Hadamard.General.canonicalProductZeroSetMultiplicityRank_differentiable
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum : Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)))
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) :
    Differentiable ℂ (canonicalProductZeroSetMultiplicityRank Z p) := by sorry
