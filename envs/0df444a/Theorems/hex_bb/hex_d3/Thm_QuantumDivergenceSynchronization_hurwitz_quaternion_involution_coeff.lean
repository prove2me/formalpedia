-- Prove2me | Theorems.hex_bb.hex_d3.Thm_QuantumDivergenceSynchronization_hurwitz_quaternion_involution_coeff
-- name    : QuantumDivergenceSynchronization.hurwitz_quaternion_involution_coeff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:38:04.200475+00:00
-- url     : https://prove2.me/theorems/bbd38348-afbc-5006-97a6-972c8c4c7c49
-- title:
--   Hurwitz quaternion involution coeff: (8) Exact Hurwitz quaternion involution sum identity over H(Z):
-- statement:
--   (8) Exact Hurwitz quaternion involution sum identity over H(Z):
--       for q = (q0, q1, q2, q3), 1*q*1 + i*q*i + j*q*j + k*q*k = -2 * conj(q) = (-2*q0, 2*q1, 2*q2, 2*q3).
--       (Here i*q*i = (-q0, -q1, q2, q3), j*q*j = (-q0, q1, -q2, q3), k*q*k = (-q0, q1, q2, -q3).)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumDivergenceSynchronization.hurwitz_quaternion_involution_coeff` from `lean/QuantumDivergenceSynchronization.lean` (`ARR-2026-3BSKHCKFX88CJVDF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Quantum Divergence Synchronization Dichotomy: Hurwitz-Dyson beta-Kahler-Monge-Birkhoff Identities, Petz f-Divergences, Pure-State Power-Fidelity T", AIRR.SCIENCE record ARR-2026-3BSKHCKFX88CJVDF, https://airr.science/papers/ARR-2026-3BSKHCKFX88CJVDF/ â€” lean/QuantumDivergenceSynchronization.lean#L126-L134

theorem QuantumDivergenceSynchronization.hurwitz_quaternion_involution_coeff (q0 q1 q2 q3 : Int) :
    (q0 + (-q0) + (-q0) + (-q0) = -2 * q0) ∧
    (q1 + (-q1) + q1 + q1 = 2 * q1) ∧
    (q2 + q2 + (-q2) + q2 = 2 * q2) ∧
    (q3 + q3 + q3 + (-q3) = 2 * q3) := by sorry
