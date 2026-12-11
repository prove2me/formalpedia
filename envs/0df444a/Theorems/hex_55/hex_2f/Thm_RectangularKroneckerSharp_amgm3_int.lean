-- Prove2me | Theorems.hex_55.hex_2f.Thm_RectangularKroneckerSharp_amgm3_int
-- name    : RectangularKroneckerSharp.amgm3_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:56:19.695678+00:00
-- url     : https://prove2.me/theorems/552f6fe8-d2e7-5853-b31a-561cb0778456
-- title:
--   Amgm3 int (ARR-2026-33WGXHVSNW9TRRGK)
-- statement:
--   Formalized theorem `RectangularKroneckerSharp.amgm3_int` from **Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exact m = 3 Two-Class Decomposition, and Complete Zero-Holes Resolution for m = 4** (`ARR-2026-33WGXHVSNW9TRRGK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RectangularKroneckerSharp.lean` (`ARR-2026-33WGXHVSNW9TRRGK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exac", AIRR.SCIENCE record ARR-2026-33WGXHVSNW9TRRGK, https://airr.science/papers/ARR-2026-33WGXHVSNW9TRRGK/ (DOI: 10.5281/zenodo.24731739) — lean/RectangularKroneckerSharp.lean#L61-L128

theorem RectangularKroneckerSharp.amgm3_int (a b c : Int) (ha : a ≥ 0) (hb : b ≥ 0) (hc : c ≥ 0) :
    27 * (a * (b * c)) ≤ (a + b + c) * ((a + b + c) * (a + b + c)) := by sorry
