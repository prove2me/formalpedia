-- Prove2me | Theorems.hex_7b.hex_17.Thm_QuantumSchrijver_thm_weierstrass_step
-- name    : QuantumSchrijver.thm_weierstrass_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:39:24.72589+00:00
-- url     : https://prove2.me/theorems/7b17080d-3fb9-54cd-9091-4c256b45ce3e
-- title:
--   Thm weierstrass step (ARR-2026-3CBHQHXKXX9VPRWM)
-- statement:
--   Formalized theorem `QuantumSchrijver.thm_weierstrass_step` from **Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-Design Phase Separation** (`ARR-2026-3CBHQHXKXX9VPRWM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumSchrijver.lean` (`ARR-2026-3CBHQHXKXX9VPRWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-", AIRR.SCIENCE record ARR-2026-3CBHQHXKXX9VPRWM, https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/ — lean/QuantumSchrijver.lean#L63-L76

theorem QuantumSchrijver.thm_weierstrass_step (P U p S : Int)
    (hP : S - U ≤ P) (hp : 0 ≤ p) (hpS : p ≤ S) (hU : 0 ≤ U) :
    S * (S - (U + p)) ≤ P * (S - p) := by sorry
