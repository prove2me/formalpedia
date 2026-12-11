-- Prove2me | Theorems.hex_ad.hex_f6.Thm_QuantumCloningEstimation_od_real_cloning_navez_cerf_specialization
-- name    : QuantumCloningEstimation.od_real_cloning_navez_cerf_specialization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:10:59.58033+00:00
-- url     : https://prove2.me/theorems/adf6e8dd-9627-5aa8-a33a-ce34863dce0e
-- title:
--   Od real cloning navez cerf specialization: Theorem 10 (Thm 3.1a): Navez-Cerf (2003) specialization at M = 2 and exact
-- statement:
--   Theorem 10 (Thm 3.1a): Navez-Cerf (2003) specialization at M = 2 and exact
--       cleared-denominator strict superiority of F_real^{1->2}(d) over
--       F_univ^{1->2}(d) = (d+3)/(2*(d+1)) for all d >= 2:
--       (d+1)*sqrt(d^2+4d+20) > 2*(d+2)*(d+3) - (d+1)*(d+6) = d^2+3d+6,
--       with exact squared excess 8*(d - 1)*(d + 2) > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCloningEstimation.od_real_cloning_navez_cerf_specialization` from `src/lean/QuantumCloningEstimation.lean` (`ARR-2026-0P333532DY9ZMAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Cloning and State-Estimation Geometry: Arbitrary-Weight Universal Secular Closure, Sharp Free Anti-Clone Thresholds, All-d/All-M O(d) Real-State P", AIRR.SCIENCE record ARR-2026-0P333532DY9ZMAZT, https://airr.science/papers/ARR-2026-0P333532DY9ZMAZT/ — src/lean/QuantumCloningEstimation.lean#L152-L173

theorem QuantumCloningEstimation.od_real_cloning_navez_cerf_specialization (d : Int) (hd : 2 ≤ d) :
    (2 * 2 + d - 2) * (2 * 2 + d - 2) + 8 * 2 = d * d + 4 * d + 20 ∧
    2 * (d + 2) * (d + 3) - (d + 1) * (d + 6) = d * d + 3 * d + 6 ∧
    (d + 1) * (d + 1) * (d * d + 4 * d + 20)
      - (2 * (d + 2) * (d + 3) - (d + 1) * (d + 6))
        * (2 * (d + 2) * (d + 3) - (d + 1) * (d + 6))
      = 8 * (d - 1) * (d + 2) ∧
    (d + 1) * (d + 1) * (d * d + 4 * d + 20)
      > (2 * (d + 2) * (d + 3) - (d + 1) * (d + 6))
        * (2 * (d + 2) * (d + 3) - (d + 1) * (d + 6)) := by sorry
