-- Prove2me | Theorems.hex_c4.hex_cd.Thm_HypergraphSreChasm_n7_crossing_sign_low_alpha
-- name    : HypergraphSreChasm.n7_crossing_sign_low_alpha
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:45:06.628636+00:00
-- url     : https://prove2.me/theorems/c4cd0223-8e54-5116-9fb3-cd4db2650b7c
-- title:
--   N7 crossing sign low alpha (ARR-2026-598929A1BT8HBTXD)
-- statement:
--   Formalized theorem `HypergraphSreChasm.n7_crossing_sign_low_alpha` from **Extremal Stabilizer Rényi Entropy of Quantum Hypergraph States: Parity-Split Dickson Ceilings, Exact GL(n,2)-Orbit Classification Through n=7, Cubic Norm Saturation, and Random-Alternating Concentration** (`ARR-2026-598929A1BT8HBTXD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HypergraphSreChasm.lean` (`ARR-2026-598929A1BT8HBTXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Stabilizer Rényi Entropy of Quantum Hypergraph States: Parity-Split Dickson Ceilings, Exact GL(n,2)-Orbit Classification Through n=7, Cubic Norm Satura", AIRR.SCIENCE record ARR-2026-598929A1BT8HBTXD, https://airr.science/papers/ARR-2026-598929A1BT8HBTXD/ — lean/HypergraphSreChasm.lean#L150-L157

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem HypergraphSreChasm.n7_crossing_sign_low_alpha (a b : Int) (ha : 0 < a) (hab : a < b) (h32 : b < 32 * a) :
    a * (b - a) * (b - 32 * a) < 0 := by sorry
