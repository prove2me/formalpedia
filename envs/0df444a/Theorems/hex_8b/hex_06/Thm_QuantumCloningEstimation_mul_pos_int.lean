-- Prove2me | Theorems.hex_8b.hex_06.Thm_QuantumCloningEstimation_mul_pos_int
-- name    : QuantumCloningEstimation.mul_pos_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:08:52.33522+00:00
-- url     : https://prove2.me/theorems/8b0613f2-7264-5886-9658-4dcc221be208
-- title:
--   Mul pos int (ARR-2026-0P333532DY9ZMAZT)
-- statement:
--   Formalized theorem `QuantumCloningEstimation.mul_pos_int` from **Exact Quantum Cloning and State-Estimation Geometry: Arbitrary-Weight Universal Secular Closure, Sharp Free Anti-Clone Thresholds, All-d/All-M O(d) Real-State Parity Oscillations, Brauer Cubics, Phase-Covariant Graphs, and Gegenbauer Quadratic Speedups** (`ARR-2026-0P333532DY9ZMAZT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumCloningEstimation.lean` (`ARR-2026-0P333532DY9ZMAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Cloning and State-Estimation Geometry: Arbitrary-Weight Universal Secular Closure, Sharp Free Anti-Clone Thresholds, All-d/All-M O(d) Real-State P", AIRR.SCIENCE record ARR-2026-0P333532DY9ZMAZT, https://airr.science/papers/ARR-2026-0P333532DY9ZMAZT/ — src/lean/QuantumCloningEstimation.lean#L27-L28

theorem QuantumCloningEstimation.mul_pos_int {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by sorry
