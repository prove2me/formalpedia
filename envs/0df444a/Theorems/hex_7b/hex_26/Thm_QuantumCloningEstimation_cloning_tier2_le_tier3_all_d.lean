-- Prove2me | Theorems.hex_7b.hex_26.Thm_QuantumCloningEstimation_cloning_tier2_le_tier3_all_d
-- name    : QuantumCloningEstimation.cloning_tier2_le_tier3_all_d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:11:23.747216+00:00
-- url     : https://prove2.me/theorems/7b26d379-e927-54f6-a83a-14838ee4644c
-- title:
--   Cloning tier2 le tier3 all d: Theorem 21 (Thm 5.1b): Exact Tier-2 <= Tier-3 separation for ALL d >= 2:
-- statement:
--   Theorem 21 (Thm 5.1b): Exact Tier-2 <= Tier-3 separation for ALL d >= 2:
--       F_pc^{1->2}(d) <= F_real^{1->2}(d) with equality iff d = 2 (strict for all d >= 3).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCloningEstimation.cloning_tier2_le_tier3_all_d` from `src/lean/QuantumCloningEstimation.lean` (`ARR-2026-0P333532DY9ZMAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Cloning and State-Estimation Geometry: Arbitrary-Weight Universal Secular Closure, Sharp Free Anti-Clone Thresholds, All-d/All-M O(d) Real-State P", AIRR.SCIENCE record ARR-2026-0P333532DY9ZMAZT, https://airr.science/papers/ARR-2026-0P333532DY9ZMAZT/ — src/lean/QuantumCloningEstimation.lean#L307-L318

theorem QuantumCloningEstimation.cloning_tier2_le_tier3_all_d (d : Int) (hd : 2 ≤ d) :
    let Rp := d * d + 4 * d - 4
    let Rr := d * d + 4 * d + 20
    ((d + 2) * (d + 2) * Rp - d * d * Rr - 4 * (d - 2) * (d - 2) = 4 * (d - 2) * (d * d + 4)) ∧
    (d * d * Rr - (d * d + 4) * (d * d + 4) = 4 * (d - 1) * (d + 2) * (d + 2)) ∧
    (0 < 4 * (d - 1) * (d + 2) * (d + 2)) := by sorry
