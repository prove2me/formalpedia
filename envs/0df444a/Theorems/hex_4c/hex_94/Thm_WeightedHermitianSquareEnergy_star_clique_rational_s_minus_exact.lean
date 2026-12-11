-- Prove2me | Theorems.hex_4c.hex_94.Thm_WeightedHermitianSquareEnergy_star_clique_rational_s_minus_exact
-- name    : WeightedHermitianSquareEnergy.star_clique_rational_s_minus_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:51:20.740069+00:00
-- url     : https://prove2.me/theorems/4c940dda-374b-5466-8b06-01baf5568f9a
-- title:
--   Star clique rational s minus exact: Exact cleared-denominator identity for the negative square energy `s^-(K_{m^4+1}(1, b*))`:
-- statement:
--   Exact cleared-denominator identity for the negative square energy `s^-(K_{m^4+1}(1, b*))`:
--       `s^- = m^2 + (m^4 - 1) * (m / (m^2 + 1))^2 = 2 m^4 / (m^2 + 1) = 2(n - 1) / (sqrt(n - 1) + 1)`.
--       Cleared of `(m^2 + 1)^2`:
--         `m^2 (m^2 + 1)^2 + (m^4 - 1) m^2 = 2 m^4 (m^2 + 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedHermitianSquareEnergy.star_clique_rational_s_minus_exact` from `src/lean/WeightedHermitianSquareEnergyCore.lean` (`ARR-2026-5FEY5KS48Z86RRND`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Sharp Spanning-Tree and Doubly Nonnegative Bounds for Weighted Hermitian Square Energy", AIRR.SCIENCE record ARR-2026-5FEY5KS48Z86RRND, https://airr.science/papers/ARR-2026-5FEY5KS48Z86RRND/ (DOI: 10.5281/zenodo.24731638) — src/lean/WeightedHermitianSquareEnergyCore.lean#L117-L137

theorem WeightedHermitianSquareEnergy.star_clique_rational_s_minus_exact (m : Int) :
    (m * m) * ((m * m + 1) * (m * m + 1)) + (m * m * m * m - 1) * (m * m) =
      2 * (m * m * m * m) * (m * m + 1) := by sorry
