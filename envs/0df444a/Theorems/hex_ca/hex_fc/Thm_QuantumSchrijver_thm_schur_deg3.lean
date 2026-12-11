-- Prove2me | Theorems.hex_ca.hex_fc.Thm_QuantumSchrijver_thm_schur_deg3
-- name    : QuantumSchrijver.thm_schur_deg3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:41:41.377146+00:00
-- url     : https://prove2.me/theorems/cafc5ad6-17c1-5eda-b381-d79ee8ee140f
-- title:
--   Thm schur deg3 (ARR-2026-3CBHQHXKXX9VPRWM)
-- statement:
--   Formalized theorem `QuantumSchrijver.thm_schur_deg3` from **Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-Design Phase Separation** (`ARR-2026-3CBHQHXKXX9VPRWM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumSchrijver.lean` (`ARR-2026-3CBHQHXKXX9VPRWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-", AIRR.SCIENCE record ARR-2026-3CBHQHXKXX9VPRWM, https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/ — lean/QuantumSchrijver.lean#L367-L445

theorem QuantumSchrijver.thm_schur_deg3 (a b c S : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = S) :
    4 * (S * (a * b + b * c + c * a)) - S * (S * S) ≤ 9 * (a * (b * c)) := by sorry
