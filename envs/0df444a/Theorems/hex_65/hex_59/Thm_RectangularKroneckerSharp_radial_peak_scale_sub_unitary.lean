-- Prove2me | Theorems.hex_65.hex_59.Thm_RectangularKroneckerSharp_radial_peak_scale_sub_unitary
-- name    : RectangularKroneckerSharp.radial_peak_scale_sub_unitary
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:55:14.936255+00:00
-- url     : https://prove2.me/theorems/6559be14-da6b-5893-b54c-94e0a1725b5b
-- title:
--   Radial peak scale sub unitary: Exact radial peak scale `R_m^2 = (3*m^2 - 4) / (m^3 - 3*m^2 + 4)` of `rho^(3*m^2 - 4)*(1 + rho^2)^(-m^3/2)`:
-- statement:
--   Exact radial peak scale `R_m^2 = (3*m^2 - 4) / (m^3 - 3*m^2 + 4)` of `rho^(3*m^2 - 4)*(1 + rho^2)^(-m^3/2)`:
--       strictly sub-unitary (`R_m^2 < 1`, i.e., `3*m^2 - 4 < m^3 - 3*m^2 + 4`) for ALL `m >= 6`,
--       and `> 1` for `m in {3, 4, 5}`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RectangularKroneckerSharp.radial_peak_scale_sub_unitary` from `lean/RectangularKroneckerSharp.lean` (`ARR-2026-33WGXHVSNW9TRRGK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exac", AIRR.SCIENCE record ARR-2026-33WGXHVSNW9TRRGK, https://airr.science/papers/ARR-2026-33WGXHVSNW9TRRGK/ (DOI: 10.5281/zenodo.24731739) — lean/RectangularKroneckerSharp.lean#L294-L301

theorem RectangularKroneckerSharp.radial_peak_scale_sub_unitary (m : Int) (hm : m ≥ 6) :
    3 * (m * m) - 4 < m * (m * m) - 3 * (m * m) + 4 := by sorry
