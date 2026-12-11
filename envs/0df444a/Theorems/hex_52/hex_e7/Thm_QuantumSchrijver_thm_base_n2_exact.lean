-- Prove2me | Theorems.hex_52.hex_e7.Thm_QuantumSchrijver_thm_base_n2_exact
-- name    : QuantumSchrijver.thm_base_n2_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:39:19.03209+00:00
-- url     : https://prove2.me/theorems/52e73519-99f4-512e-b276-31f221b82c1e
-- title:
--   Thm base n2 exact (ARR-2026-3CBHQHXKXX9VPRWM)
-- statement:
--   Formalized theorem `QuantumSchrijver.thm_base_n2_exact` from **Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-Design Phase Separation** (`ARR-2026-3CBHQHXKXX9VPRWM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumSchrijver.lean` (`ARR-2026-3CBHQHXKXX9VPRWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-", AIRR.SCIENCE record ARR-2026-3CBHQHXKXX9VPRWM, https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/ — lean/QuantumSchrijver.lean#L57-L61

theorem QuantumSchrijver.thm_base_n2_exact (p q S : Int) (h : p + q = S) :
    (S - p) * (S - q) = p * q := by sorry
