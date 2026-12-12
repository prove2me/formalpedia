-- Prove2me | Theorems.hex_a3.hex_c2.Thm_WoodallGCD_offchain_sink_projection_edge_eq
-- name    : WoodallGCD.offchain_sink_projection_edge_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:47:36.701874+00:00
-- url     : https://prove2.me/theorems/a3c2424d-c80a-55d4-b833-2bdde5e038e2
-- title:
--   Offchain sink projection edge eq: Theorem 42 (Off-Chain Sink Projection — Exact Edge-Cost Invariance for ALL `τ ≥ 3`!):
-- statement:
--   Theorem 42 (Off-Chain Sink Projection — Exact Edge-Cost Invariance for ALL `τ ≥ 3`!):
--       For any chain source `a ≤ n` (`v^{(a)}_c = 1_{c < a}`) and ANY binary sink `y ∈ {0,1}^n`,
--       there exists a coordinate `c < a` with `y c = 0` IF AND ONLY IF `a > leadOnes n y`!
--       Hence `w_pot(v^{(a)}, y) = 1_{a > L(y)} = w_pot(v^{(a)}, v^{(L(y))})` identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallGCD.offchain_sink_projection_edge_eq` from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L1033-L1049

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.offchain_sink_projection_edge_eq (n a : Nat) (y : Nat → Nat)
    (ha : a ≤ n) (hy : ∀ c, c < n → y c = 0 ∨ y c = 1) :
    (∃ c, c < a ∧ y c = 0) ↔ a > leadOnes n y := by sorry
