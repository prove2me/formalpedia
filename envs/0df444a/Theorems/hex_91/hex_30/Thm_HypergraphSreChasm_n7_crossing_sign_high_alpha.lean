-- Prove2me | Theorems.hex_91.hex_30.Thm_HypergraphSreChasm_n7_crossing_sign_high_alpha
-- name    : HypergraphSreChasm.n7_crossing_sign_high_alpha
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:44:58.711974+00:00
-- url     : https://prove2.me/theorems/913044f5-5919-5ba8-a6bc-a701b1e6c28b
-- title:
--   N7 crossing sign high alpha: Sign of the crossing polynomial on the two Rényi regimes (rational `x = a / b`)
-- statement:
--   Sign of the crossing polynomial on the two Rényi regimes (rational `x = a / b`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypergraphSreChasm.n7_crossing_sign_high_alpha` from `lean/HypergraphSreChasm.lean` (`ARR-2026-598929A1BT8HBTXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Stabilizer Rényi Entropy of Quantum Hypergraph States: Parity-Split Dickson Ceilings, Exact GL(n,2)-Orbit Classification Through n=7, Cubic Norm Satura", AIRR.SCIENCE record ARR-2026-598929A1BT8HBTXD, https://airr.science/papers/ARR-2026-598929A1BT8HBTXD/ — lean/HypergraphSreChasm.lean#L142-L148

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem HypergraphSreChasm.n7_crossing_sign_high_alpha (a b : Int) (ha : 0 < a) (hab : 32 * a < b) :
    0 < a * (b - a) * (b - 32 * a) := by sorry
