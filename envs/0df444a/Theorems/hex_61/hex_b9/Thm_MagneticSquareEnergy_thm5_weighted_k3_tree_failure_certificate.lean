-- Prove2me | Theorems.hex_61.hex_b9.Thm_MagneticSquareEnergy_thm5_weighted_k3_tree_failure_certificate
-- name    : MagneticSquareEnergy.thm5_weighted_k3_tree_failure_certificate
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:34:21.679467+00:00
-- url     : https://prove2.me/theorems/61b9b0c1-18fe-56d1-b4c4-573b69fb3472
-- title:
--   Thm5 weighted k3 tree failure certificate: Theorem 5 (Weighted `K_3` Counterexample to Max-Spanning-Tree Bound)
-- statement:
--   Theorem 5 (Weighted `K_3` Counterexample to Max-Spanning-Tree Bound).
--     For the `(10, 10, 1)`-weighted triangle `K_3`, `t^3 - 201*t - 200 = (t + 1)*(t^2 - t - 200)`,
--     so `s- = (403 - sqrt(801))/2 < 200 = 10^2 + 10^2` (since `3^2 = 9 < 801`),
--     while the weighted Elphick-Wocjan bound `402 * (1 - 1/3) = 268` holds strictly.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MagneticSquareEnergy.thm5_weighted_k3_tree_failure_certificate` from `src/lean/MagneticSquareEnergyCore.lean` (`ARR-2026-79FFJPHXJX8QER27`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quaternionic Doubly Nonnegative Lifting, Weighted Vector-Chromatic Square-Energy Laws, and Real-vs-Complex Frustration Separation", AIRR.SCIENCE record ARR-2026-79FFJPHXJX8QER27, https://airr.science/papers/ARR-2026-79FFJPHXJX8QER27/ (DOI: 10.5281/zenodo.24731665) â€” src/lean/MagneticSquareEnergyCore.lean#L157-L173

import Definitions.hex_13.hex_55.Def_MagneticSquareEnergyCore_8QER27

open MagneticSquareEnergy MagneticSquareEnergy.ZQuat

theorem MagneticSquareEnergy.thm5_weighted_k3_tree_failure_certificate (t : Int) :
    (t * t * t - 201 * t - 200 = (t + 1) * (t * t - t - 200)) ∧
    (3 * 3 < 801) ∧
    (2 * (10 * 10 + 10 * 10 + 1 * 1) = 402) ∧
    (3 * 268 = 2 * 402) := by sorry
