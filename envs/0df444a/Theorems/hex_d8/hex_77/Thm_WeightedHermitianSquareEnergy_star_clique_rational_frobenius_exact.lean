-- Prove2me | Theorems.hex_d8.hex_77.Thm_WeightedHermitianSquareEnergy_star_clique_rational_frobenius_exact
-- name    : WeightedHermitianSquareEnergy.star_clique_rational_frobenius_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:51:27.112261+00:00
-- url     : https://prove2.me/theorems/d8777bd8-7a9d-5b05-9853-7237eecd0b51
-- title:
--   Star clique rational frobenius exact: Exact Frobenius conservation `s^+ + s^- = 2 sum_{e} w_e^2` for `K_{m^4 + 1}(1, m/(m^2+1))`,
-- statement:
--   Exact Frobenius conservation `s^+ + s^- = 2 sum_{e} w_e^2` for `K_{m^4 + 1}(1, m/(m^2+1))`,
--       cleared of `(m^2 + 1)^2`:
--         `((m^3)^2 * (m^2 + 1)^2 + 2 m^4 (m^2 + 1)) = 2 m^4 (m^2 + 1)^2 + m^4 (m^4 - 1) m^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedHermitianSquareEnergy.star_clique_rational_frobenius_exact` from `src/lean/WeightedHermitianSquareEnergyCore.lean` (`ARR-2026-5FEY5KS48Z86RRND`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Sharp Spanning-Tree and Doubly Nonnegative Bounds for Weighted Hermitian Square Energy", AIRR.SCIENCE record ARR-2026-5FEY5KS48Z86RRND, https://airr.science/papers/ARR-2026-5FEY5KS48Z86RRND/ (DOI: 10.5281/zenodo.24731638) — src/lean/WeightedHermitianSquareEnergyCore.lean#L139-L184

theorem WeightedHermitianSquareEnergy.star_clique_rational_frobenius_exact (m : Int) :
    (m * m * m) * (m * m * m) * ((m * m + 1) * (m * m + 1)) + 2 * (m * m * m * m) * (m * m + 1) =
      2 * (m * m * m * m) * ((m * m + 1) * (m * m + 1)) + (m * m * m * m) * (m * m * m * m - 1) * (m * m) := by sorry
