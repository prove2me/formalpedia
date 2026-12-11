-- Prove2me | Theorems.hex_c5.hex_5f.Thm_QuantumEcology_T03_excess_species_at_least_two
-- name    : QuantumEcology.T03_excess_species_at_least_two
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:12:26.243143+00:00
-- url     : https://prove2.me/theorems/c55fbe5a-6dbe-58b7-a4c0-0f1381116d2d
-- title:
--   T03 excess species at least two: T03: Exact excess species count d^2 - d = d*(d - 1) >= 2 for all d >= 2
-- statement:
--   T03: Exact excess species count d^2 - d = d*(d - 1) >= 2 for all d >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEcology.T03_excess_species_at_least_two` from `lean/QuantumEcology.lean` (`ARR-2026-289YV3FAPZ8RMVWS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Ecology: Quadratic Violation of Gause's Competitive Exclusion Principle, Universal Operator-Lyapunov Stability, and Dephasing Extinction", AIRR.SCIENCE record ARR-2026-289YV3FAPZ8RMVWS, https://airr.science/papers/ARR-2026-289YV3FAPZ8RMVWS/ — lean/QuantumEcology.lean#L43-L52

theorem QuantumEcology.T03_excess_species_at_least_two (d : Int) (hd : d ≥ 2) :
    d * d - d ≥ 2 := by sorry
