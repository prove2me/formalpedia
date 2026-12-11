-- Prove2me | Theorems.hex_77.hex_9f.Thm_WeightedHermitianSquareEnergy_star_clique_rational_trace_zero
-- name    : WeightedHermitianSquareEnergy.star_clique_rational_trace_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:51:08.877088+00:00
-- url     : https://prove2.me/theorems/779fef0c-e9f8-5643-97ea-865dbc88a676
-- title:
--   Star clique rational trace zero: Exact trace-zero identity for the rational extremal star-embedded clique
-- statement:
--   Exact trace-zero identity for the rational extremal star-embedded clique
--       `K_{m^4 + 1}(1, b*)` where `n = m^4 + 1`, `d = n - 1 = m^4`, `b* = m / (m^2 + 1)`.
--       Its exact spectrum is:
--         * `+m^3` (multiplicity 1),
--         * `-m` (multiplicity 1),
--         * `-m / (m^2 + 1)` (multiplicity `m^4 - 1`).
--       Cleared of denominator `m^2 + 1`: `(m^3 - m)(m^2 + 1) = (m^4 - 1) m`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedHermitianSquareEnergy.star_clique_rational_trace_zero` from `src/lean/WeightedHermitianSquareEnergyCore.lean` (`ARR-2026-5FEY5KS48Z86RRND`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Sharp Spanning-Tree and Doubly Nonnegative Bounds for Weighted Hermitian Square Energy", AIRR.SCIENCE record ARR-2026-5FEY5KS48Z86RRND, https://airr.science/papers/ARR-2026-5FEY5KS48Z86RRND/ (DOI: 10.5281/zenodo.24731638) — src/lean/WeightedHermitianSquareEnergyCore.lean#L92-L105

theorem WeightedHermitianSquareEnergy.star_clique_rational_trace_zero (m : Int) :
    (m * m * m - m) * (m * m + 1) = (m * m * m * m - 1) * m := by sorry
