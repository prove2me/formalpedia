-- Prove2me | Theorems.hex_69.hex_fd.Thm_RectangularKroneckerSharp_universal_pole_gap_cleared
-- name    : RectangularKroneckerSharp.universal_pole_gap_cleared
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:54:50.829483+00:00
-- url     : https://prove2.me/theorems/69fd67ee-2db6-5f75-a871-8a2b32e5735e
-- title:
--   Universal pole gap cleared
-- statement:
--   ============================================================ 2. Universal & Sharp Global-Minimum SU(m)^3 Pole-Gap Theorems ============================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RectangularKroneckerSharp.universal_pole_gap_cleared` from `lean/RectangularKroneckerSharp.lean` (`ARR-2026-33WGXHVSNW9TRRGK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exac", AIRR.SCIENCE record ARR-2026-33WGXHVSNW9TRRGK, https://airr.science/papers/ARR-2026-33WGXHVSNW9TRRGK/ (DOI: 10.5281/zenodo.24731739) — lean/RectangularKroneckerSharp.lean#L134-L147

theorem RectangularKroneckerSharp.universal_pole_gap_cleared (m A B C dimV : Int)
    (hcs : 3 * dimV ≤ m * (A + B + C)) :
    3 * ((m * (m * m) - 3 * (m * m) + 3) - (dimV - (A + B + C - 3))) ≥
    (m - 3) * (3 * (m * m) - (A + B + C)) := by sorry
