-- Prove2me | Theorems.hex_a0.hex_d2.Thm_QuantumEntanglementCatalysis_fixed_qubit_catalyst_nmin_bernoulli_divergence
-- name    : QuantumEntanglementCatalysis.fixed_qubit_catalyst_nmin_bernoulli_divergence
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:28:11.155459+00:00
-- url     : https://prove2.me/theorems/a0d2e446-3cdd-5fe2-a8a7-8d878c13bfbc
-- title:
--   Fixed qubit catalyst nmin bernoulli divergence: Theorem 14 (Thm 4.1b): Exact Bernoulli-bound linear divergence of n_min(eta):
-- statement:
--   Theorem 14 (Thm 4.1b): Exact Bernoulli-bound linear divergence of n_min(eta):
--       for eta = a/b > 0 and any n >= 1 obeying (n - 1)*(43*n - 2)*a < 10*n*(b - 5*a),
--       the Bernoulli lower bound on S_{n+1}(p(eta)^n) - S_{n+1}(q(eta)^n) is strictly
--       positive, proving n_min(eta) > 10*(1 - 5*eta)/(43*eta) -> infinity as eta -> 0+!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEntanglementCatalysis.fixed_qubit_catalyst_nmin_bernoulli_divergence` from `src/lean/QuantumEntanglementCatalysis.lean` (`ARR-2026-4A23VH6QA99KDSMF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry: Universal k*c_k Amplification Floors, Qutrit-Qubit Envelopes, All-alpha Renyi Ceilings, Bi", AIRR.SCIENCE record ARR-2026-4A23VH6QA99KDSMF, https://airr.science/papers/ARR-2026-4A23VH6QA99KDSMF/ — src/lean/QuantumEntanglementCatalysis.lean#L361-L382

theorem QuantumEntanglementCatalysis.fixed_qubit_catalyst_nmin_bernoulli_divergence (a b n : Int)
    (ha : 0 < a) (hb : 5 * a < b) (hn : 1 ≤ n)
    (hlim : (n - 1) * (43 * n - 2) * a < 10 * n * (b - 5 * a)) :
    let q1 := b - 5 * a
    0 < 10 * n * q1 ∧
    (20 * q1 - 2 * (n - 1) * a) * (20 * q1 - 2 * a + n * (43 * a))
      - (20 * q1) * (20 * q1 + 40 * n * a)
      = 2 * a * (10 * n * q1 - (n - 1) * (43 * n - 2) * a) ∧
    (20 * q1) * (20 * q1 + 40 * n * a)
      < (20 * q1 - 2 * (n - 1) * a) * (20 * q1 - 2 * a + n * (43 * a)) := by sorry
