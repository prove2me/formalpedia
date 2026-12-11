-- Prove2me | Theorems.hex_b2.hex_a0.Thm_BesselRatioRiccatiV3_extremal_sandwich_strictly_beats_amos
-- name    : BesselRatioRiccatiV3.extremal_sandwich_strictly_beats_amos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:29:41.28577+00:00
-- url     : https://prove2.me/theorems/b2a06168-b211-5e99-ae59-e0e73f055161
-- title:
--   Extremal sandwich strictly beats amos: (2.1) Strict four-way ordering for ALL real/rational nu = n/q >= 0 and ALL x > 0:
-- statement:
--   (2.1) Strict four-way ordering for ALL real/rational nu = n/q >= 0 and ALL x > 0:
--         L_nu^{Amos}(x) < L_nu^{opt}(x) < U_nu^{opt}(x) < U_nu^{Amos}(x).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselRatioRiccatiV3.extremal_sandwich_strictly_beats_amos` from `src/lean/BesselRatioRiccatiV3.lean` (`ARR-2026-3AJ7W5BS3N9VR8KM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Two-Sided Riccati Barriers, Monotone Gauss Continued-Fraction Contraction, and Real-Order Turán-Baricz Enclosures for Modified Bessel Ratios", AIRR.SCIENCE record ARR-2026-3AJ7W5BS3N9VR8KM, https://airr.science/papers/ARR-2026-3AJ7W5BS3N9VR8KM/ (DOI: 10.5281/zenodo.24652456) — src/lean/BesselRatioRiccatiV3.lean#L125-L162

theorem BesselRatioRiccatiV3.extremal_sandwich_strictly_beats_amos
    (n q xN sUA sUO sLO sLA : Int)
    (hn : 0 ≤ n) (hq : 0 < q) (hx : 0 < xN)
    (hUA : 0 < sUA) (hUO : 0 < sUO) (hLO : 0 < sLO) (hLA : 0 < sLA)
    (hqUA : sUA * sUA = (2 * n + q) * (2 * n + q) + xN * xN)
    (hqUO : sUO * sUO = (2 * n + q) * (2 * n + 3 * q) + xN * xN)
    (hqLO : sLO * sLO = (2 * n + 3 * q) * (2 * n + 3 * q) + xN * xN)
    (hqLA : sLA * sLA = (2 * n + 2 * q) * (2 * n + 2 * q) + xN * xN) :
    ((2 * n + q) + sUA < (2 * n + q) + sUO) ∧
    ((2 * n + q) + sUO < (2 * n + q) + sLO) ∧
    ((2 * n + q) + sLO < (2 * n + 2 * q) + sLA) := by sorry
