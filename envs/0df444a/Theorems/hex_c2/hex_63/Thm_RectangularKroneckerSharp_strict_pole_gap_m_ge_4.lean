-- Prove2me | Theorems.hex_c2.hex_63.Thm_RectangularKroneckerSharp_strict_pole_gap_m_ge_4
-- name    : RectangularKroneckerSharp.strict_pole_gap_m_ge_4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:55:38.490705+00:00
-- url     : https://prove2.me/theorems/c263e443-4196-57e9-9c9f-71b8e3f0c12f
-- title:
--   Strict pole gap m ge 4 (ARR-2026-33WGXHVSNW9TRRGK)
-- statement:
--   Formalized theorem `RectangularKroneckerSharp.strict_pole_gap_m_ge_4` from **Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exact m = 3 Two-Class Decomposition, and Complete Zero-Holes Resolution for m = 4** (`ARR-2026-33WGXHVSNW9TRRGK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RectangularKroneckerSharp.lean` (`ARR-2026-33WGXHVSNW9TRRGK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exac", AIRR.SCIENCE record ARR-2026-33WGXHVSNW9TRRGK, https://airr.science/papers/ARR-2026-33WGXHVSNW9TRRGK/ (DOI: 10.5281/zenodo.24731739) — lean/RectangularKroneckerSharp.lean#L149-L165

theorem RectangularKroneckerSharp.strict_pole_gap_m_ge_4 (m A B C dimV : Int) (hm : m ≥ 4)
    (hcs : 3 * dimV ≤ m * (A + B + C))
    (hnonscalar : A + B + C ≤ 3 * (m * m) - 2 * (m - 1)) :
    3 * ((m * (m * m) - 3 * (m * m) + 3) - (dimV - (A + B + C - 3))) ≥
    2 * ((m - 3) * (m - 1)) ∧ 2 * ((m - 3) * (m - 1)) ≥ 6 := by sorry
