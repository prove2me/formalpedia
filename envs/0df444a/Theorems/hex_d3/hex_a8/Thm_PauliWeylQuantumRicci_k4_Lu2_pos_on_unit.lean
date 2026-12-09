-- Prove2me | Theorems.hex_d3.hex_a8.Thm_PauliWeylQuantumRicci_k4_Lu2_pos_on_unit
-- name    : PauliWeylQuantumRicci.k4_Lu2_pos_on_unit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:35:09.230358+00:00
-- url     : https://prove2.me/theorems/d3a87caf-8c46-56c9-b953-d1b920cdcb9b
-- title:
--   K4 Lu2 pos on unit: Theorem 25 (Positivity of `L - U2(t)` on `t = p/q ∈ [0, 1]`):
-- statement:
--   Theorem 25 (Positivity of `L - U2(t)` on `t = p/q ∈ [0, 1]`):
--       `15*q^2 - 8*p*q - 3*p^2 ≥ 4*q^2 > 0` for all `0 ≤ p ≤ q` with `q > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PauliWeylQuantumRicci.k4_Lu2_pos_on_unit` from `lean/PauliWeylQuantumRicci.lean` (`ARR-2026-6RQ26PJ1H997STG2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dual Transference, Non-Commutative Entropic Curvature Drop, and Dimension-Free Complete MLSI for Pauli and Weyl-Heisenberg Quantum Markov Semigroups", AIRR.SCIENCE record ARR-2026-6RQ26PJ1H997STG2, https://airr.science/papers/ARR-2026-6RQ26PJ1H997STG2/ â€” lean/PauliWeylQuantumRicci.lean#L439-L445

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem PauliWeylQuantumRicci.k4_Lu2_pos_on_unit (p q : Int) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q) :
    4 * (q * q) ≤ 15 * q * q - 8 * p * q - 3 * p * p := by sorry
