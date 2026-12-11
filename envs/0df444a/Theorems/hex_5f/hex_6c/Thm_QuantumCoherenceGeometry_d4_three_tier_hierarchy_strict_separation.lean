-- Prove2me | Theorems.hex_5f.hex_6c.Thm_QuantumCoherenceGeometry_d4_three_tier_hierarchy_strict_separation
-- name    : QuantumCoherenceGeometry.d4_three_tier_hierarchy_strict_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:21:18.707373+00:00
-- url     : https://prove2.me/theorems/5f6cd2d5-2c15-5046-b4c1-a96d57ab9c2d
-- title:
--   D4 three tier hierarchy strict separation: Theorem 7 (Thm 2.1b): Quantified algebraic proof of the global d = 4
-- statement:
--   Theorem 7 (Thm 2.1b): Quantified algebraic proof of the global d = 4
--       three-tier hierarchy sqrt(2) < (1 + sqrt(5))/2 < sqrt(3):
--       (i) for every Z > 0 and u > Z with u^2 <= 2*Z^2, (2*u - Z)^2 < 5*Z^2;
--       (ii) for every Z > 0 and w with (2*w - Z)^2 <= 5*Z^2, w^2 < 3*Z^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.d4_three_tier_hierarchy_strict_separation` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L130-L160

theorem QuantumCoherenceGeometry.d4_three_tier_hierarchy_strict_separation (Z u w : Int)
    (hZ : 0 < Z) (hu_gt : Z < u) (hu_sq : u * u ≤ 2 * (Z * Z))
    (hw_phi : (2 * w - Z) * (2 * w - Z) ≤ 5 * (Z * Z)) :
    (2 * u - Z) * (2 * u - Z) < 5 * (Z * Z) ∧
    w * w < 3 * (Z * Z) := by sorry
