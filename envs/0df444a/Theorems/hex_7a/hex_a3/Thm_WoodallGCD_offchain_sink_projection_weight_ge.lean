-- Prove2me | Theorems.hex_7a.hex_a3.Thm_WoodallGCD_offchain_sink_projection_weight_ge
-- name    : WoodallGCD.offchain_sink_projection_weight_ge
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:47:12.341731+00:00
-- url     : https://prove2.me/theorems/7aa3e491-d6f2-568a-9e61-cad5daa29bef
-- title:
--   Offchain sink projection weight ge: Theorem 43 (Off-Chain Sink Projection — Monotone Weight Reduction for ALL `τ ≥ 3`!):
-- statement:
--   Theorem 43 (Off-Chain Sink Projection — Monotone Weight Reduction for ALL `τ ≥ 3`!):
--       For any binary vector `y ∈ {0,1}^n`, its Hamming weight `∑_{c < n} y c` is ALWAYS
--       `≥ leadOnes n y = ‖v^{(L(y))}‖_1`! Thus projecting every off-chain sink `w ↦ v^{(L(v(w)))}`
--       never increases `Φ` while eliminating all off-chain sinks identically.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallGCD.offchain_sink_projection_weight_ge` from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L1051-L1071

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.offchain_sink_projection_weight_ge (n : Nat) (y : Nat → Nat) :
    sumFin n (fun c => (y c : Int)) ≥ (leadOnes n y : Int) := by sorry
