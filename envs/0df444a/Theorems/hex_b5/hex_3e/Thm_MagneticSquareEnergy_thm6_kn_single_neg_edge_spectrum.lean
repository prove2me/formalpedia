-- Prove2me | Theorems.hex_b5.hex_3e.Thm_MagneticSquareEnergy_thm6_kn_single_neg_edge_spectrum
-- name    : MagneticSquareEnergy.thm6_kn_single_neg_edge_spectrum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:34:27.562428+00:00
-- url     : https://prove2.me/theorems/b53ee3cf-6f90-505c-8243-4e6c7046ca76
-- title:
--   Thm6 kn single neg edge spectrum: Theorem 6 (`K_n^(1-)` Exact Discriminant & Rational Upper Bound on `L_n`)
-- statement:
--   Theorem 6 (`K_n^(1-)` Exact Discriminant & Rational Upper Bound on `L_n`).
--     For every integer `n`, `(n - 4)^2 + 4*(3*n - 7) = (n + 6)*(n - 2)`, and clearing denominator
--     `(n + 2)^2`, `((n + 2)^2 - 8)^2 - (n + 2)^2 * (n + 6) * (n - 2) = 64 > 0`,
--     proving `lambda_1(K_n^(1-)) < n - 1 - 4/(n + 2)` for all `n >= 4`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MagneticSquareEnergy.thm6_kn_single_neg_edge_spectrum` from `src/lean/MagneticSquareEnergyCore.lean` (`ARR-2026-79FFJPHXJX8QER27`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quaternionic Doubly Nonnegative Lifting, Weighted Vector-Chromatic Square-Energy Laws, and Real-vs-Complex Frustration Separation", AIRR.SCIENCE record ARR-2026-79FFJPHXJX8QER27, https://airr.science/papers/ARR-2026-79FFJPHXJX8QER27/ (DOI: 10.5281/zenodo.24731665) â€” src/lean/MagneticSquareEnergyCore.lean#L175-L202

import Definitions.hex_13.hex_55.Def_MagneticSquareEnergyCore_8QER27

open MagneticSquareEnergy MagneticSquareEnergy.ZQuat

theorem MagneticSquareEnergy.thm6_kn_single_neg_edge_spectrum (n : Int) :
    ((n - 4) * (n - 4) + 4 * (3 * n - 7) = (n + 6) * (n - 2)) ∧
    (((n + 2) * (n + 2) - 8) * ((n + 2) * (n + 2) - 8) -
      (n + 2) * (n + 2) * ((n + 6) * (n - 2)) = 64) := by sorry
