-- Prove2me | Theorems.hex_7d.hex_9c.Thm_QuantumImmunology_T28_classical_mimicry_zero_offdiag
-- name    : QuantumImmunology.T28_classical_mimicry_zero_offdiag
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:21:29.153694+00:00
-- url     : https://prove2.me/theorems/7d9cf0bc-6ca2-5450-9ce0-09f47d840d15
-- title:
--   T28 classical mimicry zero offdiag: T28: Classical mimicry immunity: at x = 0 or x = 1 when lam > alpha, autoimmunity vanishes
-- statement:
--   T28: Classical mimicry immunity: at x = 0 or x = 1 when lam > alpha, autoimmunity vanishes
--       (determinant of A(theta) = -alpha*lam*(1-x) vanishes at x=1, and off-diag vanishes at x=0,1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumImmunology.T28_classical_mimicry_zero_offdiag` from `lean/QuantumImmunology.lean` (`ARR-2026-3AJ7HA7W779B3V4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Immunology: Bipartite Determinantal Volterra Invariants, Quadrature Red Queen Integrability, Global Bipartite Burg Homeostasis, Mutually", AIRR.SCIENCE record ARR-2026-3AJ7HA7W779B3V4Z, https://airr.science/papers/ARR-2026-3AJ7HA7W779B3V4Z/ — lean/QuantumImmunology.lean#L383-L390

theorem QuantumImmunology.T28_classical_mimicry_zero_offdiag (x S : Int) :
    (x = 0 → x * (S - x) = 0) ∧ (x = S → x * (S - x) = 0) := by sorry
