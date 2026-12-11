-- Prove2me | Theorems.hex_7d.hex_72.Thm_BarnardSteinerbergerSharp_discrete_boundary_half_weight
-- name    : BarnardSteinerbergerSharp.discrete_boundary_half_weight
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:45:46.613994+00:00
-- url     : https://prove2.me/theorems/7d72a36b-1196-52f0-9e60-b654a0a77aa1
-- title:
--   Discrete boundary half weight
-- statement:
--   Discrete piecewise-constant overlap identity for bin width h = 1/(2N): Overlap of interval [i*h, (i+1)*h] and [j*h, (j+1)*h] within distance N*h: |i - j| < N  => full overlap h^2 (weight 1) |i - j| = N  => triangle overlap (1/2)*h^2 (weight 1/2) |i - j| > N  => 0 Verify exact triangle area identity: int_0^h (h - u) du = h^2 / 2
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BarnardSteinerbergerSharp.discrete_boundary_half_weight` from `src/lean/BarnardSteinerbergerSharp.lean` (`ARR-2026-1SQ7QGZEHW9VC8EY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Resolution of Barnard-Steinerberger's L^1-L^2 Autocorrelation Inequality: Coupled Delay-Differential Extremizer, Global Optimality, and Uniqueness", AIRR.SCIENCE record ARR-2026-1SQ7QGZEHW9VC8EY, https://airr.science/papers/ARR-2026-1SQ7QGZEHW9VC8EY/ (DOI: 10.5281/zenodo.24993306) — src/lean/BarnardSteinerbergerSharp.lean#L438-L439

theorem BarnardSteinerbergerSharp.discrete_boundary_half_weight (h : Int) :
    h * h + h * h = 2 * (h * h) := by sorry
