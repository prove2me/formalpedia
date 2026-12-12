-- Prove2me | Theorems.hex_c4.hex_c6.Thm_WoodallGCD_sturmian_last_eq_q_plus_1
-- name    : WoodallGCD.sturmian_last_eq_q_plus_1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:45:07.310584+00:00
-- url     : https://prove2.me/theorems/c4c6352a-2225-554c-b850-29dcec4c0f0c
-- title:
--   Sturmian last eq q plus 1: Theorem 25: Exact last entry `d*_{τ-1} = q + 1` for ALL `τ ≥ 3, ρ ≥ 1`!
-- statement:
--   Theorem 25: Exact last entry `d*_{τ-1} = q + 1` for ALL `τ ≥ 3, ρ ≥ 1`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallGCD.sturmian_last_eq_q_plus_1` from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L707-L742

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.sturmian_last_eq_q_plus_1 (τ ρ : Nat) (hτ : τ ≥ 3) (hρ : ρ ≥ 1) :
    sturmD τ ρ (τ - 1) = (ρ - 1) / τ + 1 := by sorry
