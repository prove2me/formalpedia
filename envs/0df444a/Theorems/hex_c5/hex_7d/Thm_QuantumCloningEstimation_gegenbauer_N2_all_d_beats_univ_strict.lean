-- Prove2me | Theorems.hex_c5.hex_7d.Thm_QuantumCloningEstimation_gegenbauer_N2_all_d_beats_univ_strict
-- name    : QuantumCloningEstimation.gegenbauer_N2_all_d_beats_univ_strict
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:10:29.15262+00:00
-- url     : https://prove2.me/theorems/c57dbf89-d9fa-508a-be77-f2733f2c0887
-- title:
--   Gegenbauer N2 all d beats univ strict: Theorem 25 (Thm 6.1): Exact N = 2 Gegenbauer C_4^{(d/2-1)} general-d biquadratic
-- statement:
--   Theorem 25 (Thm 6.1): Exact N = 2 Gegenbauer C_4^{(d/2-1)} general-d biquadratic
--       discriminant identity and strict superiority over universal U(d) estimation 3/(d + 2)
--       for EVERY dimension d >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCloningEstimation.gegenbauer_N2_all_d_beats_univ_strict` from `src/lean/QuantumCloningEstimation.lean` (`ARR-2026-0P333532DY9ZMAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Cloning and State-Estimation Geometry: Arbitrary-Weight Universal Secular Closure, Sharp Free Anti-Clone Thresholds, All-d/All-M O(d) Real-State P", AIRR.SCIENCE record ARR-2026-0P333532DY9ZMAZT, https://airr.science/papers/ARR-2026-0P333532DY9ZMAZT/ — src/lean/QuantumCloningEstimation.lean#L359-L369

theorem QuantumCloningEstimation.gegenbauer_N2_all_d_beats_univ_strict (d : Int) (hd : 2 ≤ d) :
    (36 * (d + 2) * (d + 2) - 4 * (d + 2) * (d + 4) * 3 = 24 * (d + 1) * (d + 2)) ∧
    (6 * (d + 1) * (d + 2) > 36) := by sorry
