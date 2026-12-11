-- Prove2me | Theorems.hex_c9.hex_c5.Thm_QuantumAllostery_T04_equilibrium_variance_ceiling
-- name    : QuantumAllostery.T04_equilibrium_variance_ceiling
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:11:44.471479+00:00
-- url     : https://prove2.me/theorems/c9c54f1e-f523-5009-9144-8f9e527e72cd
-- title:
--   T04 equilibrium variance ceiling: T04: Equilibrium N-site variance ceiling Var(N_hat) <= N^2 / 4:
-- statement:
--   T04: Equilibrium N-site variance ceiling Var(N_hat) <= N^2 / 4:
--       For any mean m in [0, N], 4 * m * (N - m) <= N^2 with equality iff 2*m = N!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumAllostery.T04_equilibrium_variance_ceiling` from `lean/QuantumAllostery.lean` (`ARR-2026-03G9K9YB7G9F1APW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Allostery and Ultrasensitive Biosensing: Breaking the Classical Matrix-Tree Hill Ceiling via Coherent Zeno Transitions", AIRR.SCIENCE record ARR-2026-03G9K9YB7G9F1APW, https://airr.science/papers/ARR-2026-03G9K9YB7G9F1APW/ — lean/QuantumAllostery.lean#L85-L97

theorem QuantumAllostery.T04_equilibrium_variance_ceiling (m N : Int) :
    4 * (m * (N - m)) ≤ N * N := by sorry
