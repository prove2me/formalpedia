-- Prove2me | Theorems.hex_c6.hex_a5.Thm_QuantumSchrijver_thm_q3_rank2_cubic_factor
-- name    : QuantumSchrijver.thm_q3_rank2_cubic_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:40:53.832883+00:00
-- url     : https://prove2.me/theorems/c6a5ce38-ad8a-55bd-8677-49b6b9b1ba32
-- title:
--   Thm q3 rank2 cubic factor: Exact cubic factorization closing the global rank-2 Q_3(C) floor L_3 = 7/4 [Theorem 5c]:
-- statement:
--   Exact cubic factorization closing the global rank-2 Q_3(C) floor L_3 = 7/4 [Theorem 5c]:
--       S^3 - 3 S s^2 - 2 s^3 = (S - 2s)(S + s)^2, so for S > 0, s >= 0,
--       0 <= S^3 - 3 S s^2 - 2 s^3 implies 2 s <= S (hence t = s^3 <= (S/2)^3 = S^3/8
--       and D_3(P) = 2 - 2t >= 7/4 for EVERY rank-2 tuple in Q_3(C)!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumSchrijver.thm_q3_rank2_cubic_factor` from `lean/QuantumSchrijver.lean` (`ARR-2026-3CBHQHXKXX9VPRWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-", AIRR.SCIENCE record ARR-2026-3CBHQHXKXX9VPRWM, https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/ — lean/QuantumSchrijver.lean#L506-L525

theorem QuantumSchrijver.thm_q3_rank2_cubic_factor (s S : Int) :
    S * (S * S) - 3 * (S * (s * s)) - 2 * (s * (s * s)) =
      (S - 2 * s) * ((S + s) * (S + s)) := by sorry
