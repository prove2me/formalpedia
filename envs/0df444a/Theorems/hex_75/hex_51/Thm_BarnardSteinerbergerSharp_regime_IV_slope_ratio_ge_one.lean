-- Prove2me | Theorems.hex_75.hex_51.Thm_BarnardSteinerbergerSharp_regime_IV_slope_ratio_ge_one
-- name    : BarnardSteinerbergerSharp.regime_IV_slope_ratio_ge_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:44:23.806484+00:00
-- url     : https://prove2.me/theorems/75519bb3-36c0-5105-8fa1-ee62eac52e47
-- title:
--   Regime IV slope ratio ge one: Monotonicity factor for delta >= 1/4: delta / (1/2 - delta) >= 1
-- statement:
--   Monotonicity factor for delta >= 1/4: delta / (1/2 - delta) >= 1
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BarnardSteinerbergerSharp.regime_IV_slope_ratio_ge_one` from `src/lean/BarnardSteinerbergerSharp.lean` (`ARR-2026-1SQ7QGZEHW9VC8EY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Resolution of Barnard-Steinerberger's L^1-L^2 Autocorrelation Inequality: Coupled Delay-Differential Extremizer, Global Optimality, and Uniqueness", AIRR.SCIENCE record ARR-2026-1SQ7QGZEHW9VC8EY, https://airr.science/papers/ARR-2026-1SQ7QGZEHW9VC8EY/ (DOI: 10.5281/zenodo.24993306) — src/lean/BarnardSteinerbergerSharp.lean#L321-L322

theorem BarnardSteinerbergerSharp.regime_IV_slope_ratio_ge_one (dN dD : Int) (hd_lo : dD ≤ 4 * dN) :
    dD - 2 * dN ≤ 2 * dN := by sorry
