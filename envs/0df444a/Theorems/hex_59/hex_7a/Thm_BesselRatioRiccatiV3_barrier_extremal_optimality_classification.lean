-- Prove2me | Theorems.hex_59.hex_7a.Thm_BesselRatioRiccatiV3_barrier_extremal_optimality_classification
-- name    : BesselRatioRiccatiV3.barrier_extremal_optimality_classification
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:28:58.975468+00:00
-- url     : https://prove2.me/theorems/597ae966-c84f-57f9-9a9b-48e81abd7c50
-- title:
--   Barrier extremal optimality classification: (2.2) Extremal Parameter-Space Classification for Upper & Lower Riccati Barriers
-- statement:
--   (2.2) Extremal Parameter-Space Classification for Upper & Lower Riccati Barriers.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselRatioRiccatiV3.barrier_extremal_optimality_classification` from `src/lean/BesselRatioRiccatiV3.lean` (`ARR-2026-3AJ7W5BS3N9VR8KM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Two-Sided Riccati Barriers, Monotone Gauss Continued-Fraction Contraction, and Real-Order Turán-Baricz Enclosures for Modified Bessel Ratios", AIRR.SCIENCE record ARR-2026-3AJ7W5BS3N9VR8KM, https://airr.science/papers/ARR-2026-3AJ7W5BS3N9VR8KM/ (DOI: 10.5281/zenodo.24652456) — src/lean/BesselRatioRiccatiV3.lean#L164-L196

theorem BesselRatioRiccatiV3.barrier_extremal_optimality_classification
    (n q aN bN sN : Int) (hn : 0 ≤ n) (hq : 0 < q) (hb : 0 < bN) :
    ((0 ≤ 2 * (2 * n) + 2 * q - 2 * aN) ↔ (aN ≤ 2 * n + q)) ∧
    ((0 ≤ (2 * (2 * n) + 2 * (2 * q)) * (2 * n + q) - (2 * n + q) * (2 * n + q) - bN * bN) ↔
      (bN * bN ≤ (2 * n + q) * (2 * n + 3 * q))) ∧
    ((2 * n + 2 * q) * (2 * n + 2 * q) - (2 * n + q) * (2 * n + 3 * q) = q * q) ∧
    ((4 * n + 4 * q - ((2 * n + q) + bN) ≤ 0) ↔ (2 * n + 3 * q ≤ bN)) ∧
    ((2 * n + 3 * q ≤ bN) -> (bN < sN) ->
      ((2 * (2 * n) + 2 * (2 * q)) * (2 * n + q) - (2 * n + q) * (2 * n + q) - bN * bN) * sN +
      2 * (bN * bN) * q < 0) := by sorry
