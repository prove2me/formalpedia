-- Prove2me | Theorems.hex_9a.hex_50.Thm_WoodallGCD_sturmian_greedy_capacity_sufficient
-- name    : WoodallGCD.sturmian_greedy_capacity_sufficient
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:46:36.509892+00:00
-- url     : https://prove2.me/theorems/9a50b151-5295-5795-a652-dc5e27c54ebf
-- title:
--   Sturmian greedy capacity sufficient: Theorem 26: Exact Sturmian greedy capacity sufficiency — for EVERY `τ ≥ 3, ρ ≥ 1` and
-- statement:
--   Theorem 26: Exact Sturmian greedy capacity sufficiency — for EVERY `τ ≥ 3, ρ ≥ 1` and
--       every color `c ≤ τ - 3`, the remaining capacity `τ * ∑_{i=c+1}^{τ-1} d*_i` is at least
--       `(τ - 1 - c) * ρ`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallGCD.sturmian_greedy_capacity_sufficient` from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L744-L769

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.sturmian_greedy_capacity_sufficient (τ ρ c : Nat) (hτ : τ ≥ 3) (hρ : ρ ≥ 1) (hc : c ≤ τ - 3) :
    τ * (ρ - sumNat (c + 1) (sturmD τ ρ)) ≥ (τ - 1 - c) * ρ := by sorry
