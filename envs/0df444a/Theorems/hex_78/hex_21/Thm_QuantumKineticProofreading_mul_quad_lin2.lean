-- Prove2me | Theorems.hex_78.hex_21.Thm_QuantumKineticProofreading_mul_quad_lin2
-- name    : QuantumKineticProofreading.mul_quad_lin2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:30:18.537245+00:00
-- url     : https://prove2.me/theorems/782146b2-edb1-513c-a2ed-4aac6038b196
-- title:
--   Mul quad lin2: Constructive multiplication of a quadratic form by a linear form in (p, q)
-- statement:
--   Constructive multiplication of a quadratic form by a linear form in (p, q).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKineticProofreading.mul_quad_lin2` from `lean/QuantumKineticProofreading.lean` (`ARR-2026-5XW1JR6MZP9X98SA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Kinetic Proofreading: Universal f^(2N+1) Zeno-Hopfield Exponent Doubling, Exact Speed-Accuracy-Dissipation Pareto Dominance, Re-Entrant ", AIRR.SCIENCE record ARR-2026-5XW1JR6MZP9X98SA, https://airr.science/papers/ARR-2026-5XW1JR6MZP9X98SA/ — lean/QuantumKineticProofreading.lean#L53-L72

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem QuantumKineticProofreading.mul_quad_lin2 (a b c d e p q : Int) :
    (a * (p * p) + b * (p * q) + c * (q * q)) * (d * p + e * q) =
    (a * d) * (p * p * p) + (a * e + b * d) * (p * p * q) +
    (b * e + c * d) * (p * q * q) + (c * e) * (q * q * q) := by sorry
