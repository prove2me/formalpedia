-- Prove2me | Theorems.hex_bf.hex_aa.Thm_HypergraphSreChasm_random_alt_alpha2_cleared
-- name    : HypergraphSreChasm.random_alt_alpha2_cleared
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:46:38.511703+00:00
-- url     : https://prove2.me/theorems/bfaa8ee1-2c3d-590f-bd82-59da35275a46
-- title:
--   Random alt alpha2 cleared: ! ## Section 5: General Alpha=2 Random-Alternating Formula & Exact Density Gain
-- statement:
--   ! ## Section 5: General Alpha=2 Random-Alternating Formula & Exact Density Gain
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypergraphSreChasm.random_alt_alpha2_cleared` from `lean/HypergraphSreChasm.lean` (`ARR-2026-598929A1BT8HBTXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Stabilizer Rényi Entropy of Quantum Hypergraph States: Parity-Split Dickson Ceilings, Exact GL(n,2)-Orbit Classification Through n=7, Cubic Norm Satura", AIRR.SCIENCE record ARR-2026-598929A1BT8HBTXD, https://airr.science/papers/ARR-2026-598929A1BT8HBTXD/ — lean/HypergraphSreChasm.lean#L299-L328

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem HypergraphSreChasm.random_alt_alpha2_cleared (n : Nat) (hn : 2 ≤ n) :
    4 ^ n + 4 * (2 ^ n - 1) * (3 * 2 ^ (n - 1) - 2)
      = 7 * 4 ^ n - 14 * 2 ^ n + 8 := by sorry
