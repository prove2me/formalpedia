-- Prove2me | Theorems.hex_8c.hex_30.Thm_HypergraphSreChasm_dickson_even_strictly_tighter
-- name    : HypergraphSreChasm.dickson_even_strictly_tighter
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:45:21.781131+00:00
-- url     : https://prove2.me/theorems/8c301f7e-34ec-5b3f-9dd4-1edf1e7610be
-- title:
--   Dickson even strictly tighter: Odd-vs-even parity-split Dickson ceiling gap for all `n >= 2`
-- statement:
--   Odd-vs-even parity-split Dickson ceiling gap for all `n >= 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypergraphSreChasm.dickson_even_strictly_tighter` from `lean/HypergraphSreChasm.lean` (`ARR-2026-598929A1BT8HBTXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Stabilizer Rényi Entropy of Quantum Hypergraph States: Parity-Split Dickson Ceilings, Exact GL(n,2)-Orbit Classification Through n=7, Cubic Norm Satura", AIRR.SCIENCE record ARR-2026-598929A1BT8HBTXD, https://airr.science/papers/ARR-2026-598929A1BT8HBTXD/ — lean/HypergraphSreChasm.lean#L185-L192

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem HypergraphSreChasm.dickson_even_strictly_tighter (n : Nat) (hn : 2 ≤ n) :
    3 * 2 ^ (n - 1) - 1 < 5 * 2 ^ (n - 1) - 2 := by sorry
