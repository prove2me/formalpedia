-- Prove2me | Theorems.hex_c9.hex_21.Thm_WoodallGCD_sturmian_m0_cut_subcase2a
-- name    : WoodallGCD.sturmian_m0_cut_subcase2a
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:46:42.472327+00:00
-- url     : https://prove2.me/theorems/c921f2b6-82ec-547a-b47f-580b45188d54
-- title:
--   Sturmian m0 cut subcase2a: Theorem 28: Constant-cycle M_dicut Subcase 2a (`τ - 1 ∉ U`): `m₀ = 1 + (ρ - d*_{τ-1})`!
-- statement:
--   Theorem 28: Constant-cycle M_dicut Subcase 2a (`τ - 1 ∉ U`): `m₀ = 1 + (ρ - d*_{τ-1})`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallGCD.sturmian_m0_cut_subcase2a` from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L779-L785

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.sturmian_m0_cut_subcase2a (τ ρ : Nat) (hτ : τ ≥ 3) (hρ : ρ ≥ 1) :
    sturmM0 τ ρ = 1 + (ρ - sturmD τ ρ (τ - 1)) := by sorry
