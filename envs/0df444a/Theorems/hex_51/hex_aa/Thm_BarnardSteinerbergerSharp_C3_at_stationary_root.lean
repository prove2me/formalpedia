-- Prove2me | Theorems.hex_51.hex_aa.Thm_BarnardSteinerbergerSharp_C3_at_stationary_root
-- name    : BarnardSteinerbergerSharp.C3_at_stationary_root
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:45:16.446986+00:00
-- url     : https://prove2.me/theorems/51aa45d0-c476-5d40-a28f-b9fcfb6336d4
-- title:
--   C3 at stationary root
-- statement:
--   Exact C3* simplification at stationary root lam*I2 = mu*I1: Q_form = lam*I2 + mu*I1 = 2*lam*I2 => Q_form^2 = 4*lam^2*I2^2
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BarnardSteinerbergerSharp.C3_at_stationary_root` from `src/lean/BarnardSteinerbergerSharp.lean` (`ARR-2026-1SQ7QGZEHW9VC8EY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Resolution of Barnard-Steinerberger's L^1-L^2 Autocorrelation Inequality: Coupled Delay-Differential Extremizer, Global Optimality, and Uniqueness", AIRR.SCIENCE record ARR-2026-1SQ7QGZEHW9VC8EY, https://airr.science/papers/ARR-2026-1SQ7QGZEHW9VC8EY/ (DOI: 10.5281/zenodo.24993306) — src/lean/BarnardSteinerbergerSharp.lean#L376-L377

theorem BarnardSteinerbergerSharp.C3_at_stationary_root (lam I2 mu I1 : Int) (hbal : lam * I2 = mu * I1) :
    lam * I2 + mu * I1 = 2 * (lam * I2) := by sorry
