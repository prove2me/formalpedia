-- Prove2me | Theorems.hex_83.hex_3d.Thm_BarnardSteinerbergerSharp_regime_IV_denom_bounds
-- name    : BarnardSteinerbergerSharp.regime_IV_denom_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:44:17.815315+00:00
-- url     : https://prove2.me/theorems/833d8a9e-f7f5-5e6b-92da-29443d7358d1
-- title:
--   Regime IV denom bounds
-- statement:
--   Monotonicity of denominators for delta = dN/dD in [1/4, 1/3]: (a) 1/delta >= 3 (i.e. 3*dN <= dD) => M1^2/delta >= 3*M1^2 and (4/3)*M3^2/delta >= 4*M3^2 (b) 1/(1/2 - delta) >= 4 (i.e. dD <= 4*dN) => M2^2/(1/2 - delta) >= 4*M2^2
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BarnardSteinerbergerSharp.regime_IV_denom_bounds` from `src/lean/BarnardSteinerbergerSharp.lean` (`ARR-2026-1SQ7QGZEHW9VC8EY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Resolution of Barnard-Steinerberger's L^1-L^2 Autocorrelation Inequality: Coupled Delay-Differential Extremizer, Global Optimality, and Uniqueness", AIRR.SCIENCE record ARR-2026-1SQ7QGZEHW9VC8EY, https://airr.science/papers/ARR-2026-1SQ7QGZEHW9VC8EY/ (DOI: 10.5281/zenodo.24993306) — src/lean/BarnardSteinerbergerSharp.lean#L315-L318

theorem BarnardSteinerbergerSharp.regime_IV_denom_bounds (dN dD : Int)
    (hd_lo : dD ≤ 4 * dN) (hd_hi : 3 * dN ≤ dD) :
    4 * (dD - 2 * dN) ≤ 2 * dD ∧ 3 * dN ≤ dD := by sorry
