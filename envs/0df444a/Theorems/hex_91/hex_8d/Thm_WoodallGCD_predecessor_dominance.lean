-- Prove2me | Theorems.hex_91.hex_8d.Thm_WoodallGCD_predecessor_dominance
-- name    : WoodallGCD.predecessor_dominance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:43:49.659992+00:00
-- url     : https://prove2.me/theorems/918d211d-cdf5-526f-a0be-acf8632f2336
-- title:
--   Predecessor dominance: Theorem 7: Predecessor dominance — if `τ ≥ 3`, `(τ - 1)*t_s + t_{s-1} ≥ -(τ - 2)`,
-- statement:
--   Theorem 7: Predecessor dominance — if `τ ≥ 3`, `(τ - 1)*t_s + t_{s-1} ≥ -(τ - 2)`,
--       and `t_s ≤ -1`, then `t_{s-1} ≥ -t_s` AND `t_{s-1} ≥ 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallGCD.predecessor_dominance` from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L163-L176

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.predecessor_dominance (τ : Nat) (hτ : τ ≥ 3) (ts tprev : Int)
    (hrec : ((τ - 1 : Nat) : Int) * ts + tprev ≥ -((τ - 2 : Nat) : Int))
    (hneg : ts ≤ -1) :
    tprev ≥ -ts ∧ tprev ≥ 1 := by sorry
