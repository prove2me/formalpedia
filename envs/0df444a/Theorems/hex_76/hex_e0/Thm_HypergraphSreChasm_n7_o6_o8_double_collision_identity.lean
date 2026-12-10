-- Prove2me | Theorems.hex_76.hex_e0.Thm_HypergraphSreChasm_n7_o6_o8_double_collision_identity
-- name    : HypergraphSreChasm.n7_o6_o8_double_collision_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:44:46.906166+00:00
-- url     : https://prove2.me/theorems/76e0e85a-3df3-5843-b137-db75107e4ed6
-- title:
--   N7 o6 o8 double collision identity: Exact double-collision crossing factorization between `O_8` and `O_6`:
-- statement:
--   Exact double-collision crossing factorization between `O_8` and `O_6`:
--       `P_8(x) - P_6(x) = (13x + 82x^2 + 32x^3) - (1 + 126x^2) = (x - 1)(4x - 1)(8x - 1)`,
--       vanishing at BOTH `x = 1/4` (`alpha = 2`) and `x = 1/8` (`alpha = 5/2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypergraphSreChasm.n7_o6_o8_double_collision_identity` from `lean/HypergraphSreChasm.lean` (`ARR-2026-598929A1BT8HBTXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Stabilizer Rényi Entropy of Quantum Hypergraph States: Parity-Split Dickson Ceilings, Exact GL(n,2)-Orbit Classification Through n=7, Cubic Norm Satura", AIRR.SCIENCE record ARR-2026-598929A1BT8HBTXD, https://airr.science/papers/ARR-2026-598929A1BT8HBTXD/ — lean/HypergraphSreChasm.lean#L127-L133

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem HypergraphSreChasm.n7_o6_o8_double_collision_identity (x : Int) :
    (13 * x + 82 * x * x + 32 * x * x * x) - (1 + 126 * x * x)
      = (x - 1) * (4 * x - 1) * (8 * x - 1) := by sorry
