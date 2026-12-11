-- Prove2me | Theorems.hex_bc.hex_72.Thm_BarnardSteinerbergerSharp_region_III_oscillation_cancels
-- name    : BarnardSteinerbergerSharp.region_III_oscillation_cancels
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:44:41.36785+00:00
-- url     : https://prove2.me/theorems/bc72b270-7bbe-57e9-975a-21d3afecfb9b
-- title:
--   Region III oscillation cancels: Exact Region I-III L2 cancellation: int_u2 + int_vw2 = (d/2 + S) + (2*c^2*d + d/2 - S) = d*(1 + 2*c^2)
-- statement:
--   Exact Region I-III L2 cancellation: int_u2 + int_vw2 = (d/2 + S) + (2*c^2*d + d/2 - S) = d*(1 + 2*c^2)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BarnardSteinerbergerSharp.region_III_oscillation_cancels` from `src/lean/BarnardSteinerbergerSharp.lean` (`ARR-2026-1SQ7QGZEHW9VC8EY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Resolution of Barnard-Steinerberger's L^1-L^2 Autocorrelation Inequality: Coupled Delay-Differential Extremizer, Global Optimality, and Uniqueness", AIRR.SCIENCE record ARR-2026-1SQ7QGZEHW9VC8EY, https://airr.science/papers/ARR-2026-1SQ7QGZEHW9VC8EY/ (DOI: 10.5281/zenodo.24993306) — src/lean/BarnardSteinerbergerSharp.lean#L340-L341

theorem BarnardSteinerbergerSharp.region_III_oscillation_cancels (half_d osc two_c2_d : Int) :
    (half_d + osc) + (two_c2_d + half_d - osc) = 2 * half_d + two_c2_d := by sorry
