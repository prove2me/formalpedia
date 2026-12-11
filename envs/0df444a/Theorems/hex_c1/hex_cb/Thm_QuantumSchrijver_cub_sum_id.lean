-- Prove2me | Theorems.hex_c1.hex_cb.Thm_QuantumSchrijver_cub_sum_id
-- name    : QuantumSchrijver.cub_sum_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:39:01.086106+00:00
-- url     : https://prove2.me/theorems/c1cb24e1-ad5c-51b2-9eb0-eeec0616716e
-- title:
--   Cub sum id (ARR-2026-3CBHQHXKXX9VPRWM)
-- statement:
--   Formalized theorem `QuantumSchrijver.cub_sum_id` from **Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-Design Phase Separation** (`ARR-2026-3CBHQHXKXX9VPRWM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumSchrijver.lean` (`ARR-2026-3CBHQHXKXX9VPRWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-", AIRR.SCIENCE record ARR-2026-3CBHQHXKXX9VPRWM, https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/ — lean/QuantumSchrijver.lean#L22-L35

theorem QuantumSchrijver.cub_sum_id (a b c : Int) :
    (a + b + c) * (a + b + c) * (a + b + c) =
      a * (a * a) + b * (b * b) + c * (c * c) +
      3 * (a + b + c) * (a * b + b * c + c * a) - 3 * (a * (b * c)) := by sorry
