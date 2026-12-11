-- Prove2me | Theorems.hex_4e.hex_cd.Thm_RectangularKroneckerSharp_sq_sub_int
-- name    : RectangularKroneckerSharp.sq_sub_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:54:33.290889+00:00
-- url     : https://prove2.me/theorems/4ecdc13a-df45-5211-b7b5-438ed6314c05
-- title:
--   Sq sub int (ARR-2026-33WGXHVSNW9TRRGK)
-- statement:
--   Formalized theorem `RectangularKroneckerSharp.sq_sub_int` from **Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exact m = 3 Two-Class Decomposition, and Complete Zero-Holes Resolution for m = 4** (`ARR-2026-33WGXHVSNW9TRRGK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RectangularKroneckerSharp.lean` (`ARR-2026-33WGXHVSNW9TRRGK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exac", AIRR.SCIENCE record ARR-2026-33WGXHVSNW9TRRGK, https://airr.science/papers/ARR-2026-33WGXHVSNW9TRRGK/ (DOI: 10.5281/zenodo.24731739) — lean/RectangularKroneckerSharp.lean#L43-L45

theorem RectangularKroneckerSharp.sq_sub_int (x y : Int) : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by sorry
