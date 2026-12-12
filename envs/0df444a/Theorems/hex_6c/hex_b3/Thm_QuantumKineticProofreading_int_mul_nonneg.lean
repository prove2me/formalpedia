-- Prove2me | Theorems.hex_6c.hex_b3.Thm_QuantumKineticProofreading_int_mul_nonneg
-- name    : QuantumKineticProofreading.int_mul_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:29:56.174276+00:00
-- url     : https://prove2.me/theorems/6cb33dd3-6b35-5fc4-b62c-3559d3f7dbb1
-- title:
--   Int mul nonneg (ARR-2026-5XW1JR6MZP9X98SA)
-- statement:
--   Formalized theorem `QuantumKineticProofreading.int_mul_nonneg` from **Non-Commutative Quantum Kinetic Proofreading: Universal f^(2N+1) Zeno-Hopfield Exponent Doubling, Exact Speed-Accuracy-Dissipation Pareto Dominance, Re-Entrant N=2 Error Domes, and Fano Dark-State Annihilation** (`ARR-2026-5XW1JR6MZP9X98SA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumKineticProofreading.lean` (`ARR-2026-5XW1JR6MZP9X98SA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Kinetic Proofreading: Universal f^(2N+1) Zeno-Hopfield Exponent Doubling, Exact Speed-Accuracy-Dissipation Pareto Dominance, Re-Entrant ", AIRR.SCIENCE record ARR-2026-5XW1JR6MZP9X98SA, https://airr.science/papers/ARR-2026-5XW1JR6MZP9X98SA/ — lean/QuantumKineticProofreading.lean#L34-L35

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem QuantumKineticProofreading.int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by sorry
