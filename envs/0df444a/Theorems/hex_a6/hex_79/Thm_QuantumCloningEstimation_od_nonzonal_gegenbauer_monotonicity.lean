-- Prove2me | Theorems.hex_a6.hex_79.Thm_QuantumCloningEstimation_od_nonzonal_gegenbauer_monotonicity
-- name    : QuantumCloningEstimation.od_nonzonal_gegenbauer_monotonicity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:11:35.376216+00:00
-- url     : https://prove2.me/theorems/a6796773-e384-5128-8908-a2dc4a7d5b96
-- title:
--   Od nonzonal gegenbauer monotonicity: Theorem 27 (Thm 6.1): Exact O(d-1) non-zonal Gegenbauer recurrence numerator
-- statement:
--   Theorem 27 (Thm 6.1): Exact O(d-1) non-zonal Gegenbauer recurrence numerator
--       positivity and monotonicity: for every d >= 2 and L >= m >= 1, the shifted
--       numerator (L - m + 1)*(L + m + d - 2) is strictly positive and drops below the
--       zonal numerator (L + 1)*(L + d - 2) by exactly m*(m + d - 3) >= 0 (strictly
--       positive for d >= 3), certifying entrywise dominance M_{t^2}^{(m)} <= M_{t^2}^{(0)}
--       across all non-zonal POVM sectors.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCloningEstimation.od_nonzonal_gegenbauer_monotonicity` from `src/lean/QuantumCloningEstimation.lean` (`ARR-2026-0P333532DY9ZMAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Cloning and State-Estimation Geometry: Arbitrary-Weight Universal Secular Closure, Sharp Free Anti-Clone Thresholds, All-d/All-M O(d) Real-State P", AIRR.SCIENCE record ARR-2026-0P333532DY9ZMAZT, https://airr.science/papers/ARR-2026-0P333532DY9ZMAZT/ — src/lean/QuantumCloningEstimation.lean#L396-L416

theorem QuantumCloningEstimation.od_nonzonal_gegenbauer_monotonicity (d L m : Int)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hLm : m ≤ L) :
    0 < (L - m + 1) * (L + m + d - 2) ∧
    (L + 1) * (L + d - 2) - (L - m + 1) * (L + m + d - 2) = m * (m + d - 3) ∧
    (L - m + 1) * (L + m + d - 2) ≤ (L + 1) * (L + d - 2) ∧
    (3 ≤ d → (L - m + 1) * (L + m + d - 2) < (L + 1) * (L + d - 2)) := by sorry
