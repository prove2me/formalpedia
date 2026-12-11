-- Prove2me | Theorems.hex_59.hex_c7.Thm_QuantumCloningEstimation_od_real_cloning_odd_ell0_dominates
-- name    : QuantumCloningEstimation.od_real_cloning_odd_ell0_dominates
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:10:53.468589+00:00
-- url     : https://prove2.me/theorems/59c794ae-9936-5198-879e-2a3d4287ca52
-- title:
--   Od real cloning odd ell0 dominates: Theorem 9 (Thm 3.1a): Odd-M O(d) real-state cloning scalar irrep ell = 0 strictly
-- statement:
--   Theorem 9 (Thm 3.1a): Odd-M O(d) real-state cloning scalar irrep ell = 0 strictly
--       dominates every even harmonic block ell >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCloningEstimation.od_real_cloning_odd_ell0_dominates` from `src/lean/QuantumCloningEstimation.lean` (`ARR-2026-0P333532DY9ZMAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Cloning and State-Estimation Geometry: Arbitrary-Weight Universal Secular Closure, Sharp Free Anti-Clone Thresholds, All-d/All-M O(d) Real-State P", AIRR.SCIENCE record ARR-2026-0P333532DY9ZMAZT, https://airr.science/papers/ARR-2026-0P333532DY9ZMAZT/ — src/lean/QuantumCloningEstimation.lean#L138-L150

theorem QuantumCloningEstimation.od_real_cloning_odd_ell0_dominates (d M ell : Int)
    (hd : 2 ≤ d) (hell : 2 ≤ ell) :
    let det := -2 * M + (ell - 1) * (d + ell - 1)
    let tr := 2 * M + d - 2
    (2 * (2 * M + d - 1) - tr) * (2 * (2 * M + d - 1) - tr) - (tr * tr - 4 * det)
      = 4 * (d - 1) + 4 * (ell - 1) * (d + ell - 1) ∧
    0 < 4 * (d - 1) + 4 * (ell - 1) * (d + ell - 1) := by sorry
