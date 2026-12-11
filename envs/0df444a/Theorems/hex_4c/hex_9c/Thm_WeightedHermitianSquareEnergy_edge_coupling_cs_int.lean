-- Prove2me | Theorems.hex_4c.hex_9c.Thm_WeightedHermitianSquareEnergy_edge_coupling_cs_int
-- name    : WeightedHermitianSquareEnergy.edge_coupling_cs_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:50:56.937906+00:00
-- url     : https://prove2.me/theorems/4c9c748d-1238-5c94-a6bf-0b7eef3e885c
-- title:
--   Edge coupling cs int: Exact cleared-denominator Cauchy-Schwarz edge-coupling inequality underlying
-- statement:
--   Exact cleared-denominator Cauchy-Schwarz edge-coupling inequality underlying
--       Theorem 1.1 (Universal Weighted Hermitian Square-Energy Dual SDP):
--       for any `a >= 0, b > 0` (representing `t = a / b`) and any `x, y : Int`,
--         `a * b * (x + y)^2 <= a * (a + b) * x^2 + b * (a + b) * y^2`,
--       with exact non-negative difference `(a * x - b * y)^2`.
--       Dividing by `b * (a + b)` gives `y^2 >= (t / (t + 1)) (x + y)^2 - t x^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedHermitianSquareEnergy.edge_coupling_cs_int` from `src/lean/WeightedHermitianSquareEnergyCore.lean` (`ARR-2026-5FEY5KS48Z86RRND`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Sharp Spanning-Tree and Doubly Nonnegative Bounds for Weighted Hermitian Square Energy", AIRR.SCIENCE record ARR-2026-5FEY5KS48Z86RRND, https://airr.science/papers/ARR-2026-5FEY5KS48Z86RRND/ (DOI: 10.5281/zenodo.24731638) — src/lean/WeightedHermitianSquareEnergyCore.lean#L23-L74

theorem WeightedHermitianSquareEnergy.edge_coupling_cs_int (a b x y : Int) :
    a * b * ((x + y) * (x + y)) <=
      a * (a + b) * (x * x) + b * (a + b) * (y * y) := by sorry
