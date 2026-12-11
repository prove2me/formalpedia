-- Prove2me | Theorems.hex_ac.hex_48.Thm_QuantumCloningEstimation_cloning_tier1_lt_tier2_all_d
-- name    : QuantumCloningEstimation.cloning_tier1_lt_tier2_all_d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:10:05.194561+00:00
-- url     : https://prove2.me/theorems/ac48dbdc-17e1-5319-b1e5-3d3ae44a9100
-- title:
--   Cloning tier1 lt tier2 all d: Theorem 20 (Thm 5.1b): Strict Tier-1 < Tier-2 separation for ALL d >= 2:
-- statement:
--   Theorem 20 (Thm 5.1b): Strict Tier-1 < Tier-2 separation for ALL d >= 2:
--       F_pc^{1->2}(d) > F_univ^{1->2}(d), verified by exact identity
--       (d+1)^2*(d^2+4d-4) - (d^2+3d-2)^2 = 8*(d - 1) > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCloningEstimation.cloning_tier1_lt_tier2_all_d` from `src/lean/QuantumCloningEstimation.lean` (`ARR-2026-0P333532DY9ZMAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Cloning and State-Estimation Geometry: Arbitrary-Weight Universal Secular Closure, Sharp Free Anti-Clone Thresholds, All-d/All-M O(d) Real-State P", AIRR.SCIENCE record ARR-2026-0P333532DY9ZMAZT, https://airr.science/papers/ARR-2026-0P333532DY9ZMAZT/ — src/lean/QuantumCloningEstimation.lean#L298-L305

theorem QuantumCloningEstimation.cloning_tier1_lt_tier2_all_d (d : Int) (hd : 2 ≤ d) :
    (d + 1) * (d + 1) * (d * d + 4 * d - 4) - (d * d + 3 * d - 2) * (d * d + 3 * d - 2)
      = 8 * (d - 1) ∧
    0 < 8 * (d - 1) := by sorry
