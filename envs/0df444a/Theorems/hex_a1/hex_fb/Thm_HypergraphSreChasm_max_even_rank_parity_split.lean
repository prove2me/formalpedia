-- Prove2me | Theorems.hex_a1.hex_fb.Thm_HypergraphSreChasm_max_even_rank_parity_split
-- name    : HypergraphSreChasm.max_even_rank_parity_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:44:15.02531+00:00
-- url     : https://prove2.me/theorems/a1fbfc91-065b-5c2b-b722-e965cad18f31
-- title:
--   Max even rank parity split: Structural parity split of the maximum even rank `2 * ⌊(n - 1) / 2⌋`:
-- statement:
--   Structural parity split of the maximum even rank `2 * ⌊(n - 1) / 2⌋`:
--       odd `n = 2m + 1` reaches `n - 1`, whereas even `n = 2m + 2` is capped at `n - 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypergraphSreChasm.max_even_rank_parity_split` from `lean/HypergraphSreChasm.lean` (`ARR-2026-598929A1BT8HBTXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Stabilizer Rényi Entropy of Quantum Hypergraph States: Parity-Split Dickson Ceilings, Exact GL(n,2)-Orbit Classification Through n=7, Cubic Norm Satura", AIRR.SCIENCE record ARR-2026-598929A1BT8HBTXD, https://airr.science/papers/ARR-2026-598929A1BT8HBTXD/ — lean/HypergraphSreChasm.lean#L96-L102

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem HypergraphSreChasm.max_even_rank_parity_split (m : Nat) :
    2 * (((2 * m + 1) - 1) / 2) = 2 * m ∧
    2 * (((2 * m + 2) - 1) / 2) = 2 * m ∧
    2 * (((2 * m + 2) - 1) / 2) + 2 = 2 * m + 2 := by sorry
