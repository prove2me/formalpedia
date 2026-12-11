-- Prove2me | Theorems.hex_4b.hex_86.Thm_RectangularKroneckerSharp_l1_flat_convergence_margin_m_ge_4
-- name    : RectangularKroneckerSharp.l1_flat_convergence_margin_m_ge_4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:56:08.377718+00:00
-- url     : https://prove2.me/theorems/4b86c41a-04e1-5ffa-8b2b-8d2d8f6ad83c
-- title:
--   L1 flat convergence margin m ge 4: **Exact Flat Degree-Excess Margin for Absolute `L^1(t_0^3)` Convergence (`m >= 4`):**
-- statement:
--   **Exact Flat Degree-Excess Margin for Absolute `L^1(t_0^3)` Convergence (`m >= 4`):**
--       If `3*|Z_0| <= m*(A + B + C)` and `3*m^2 - (A + B + C) >= m * d_par` (`d_par >= 1`),
--       then for any subspace `W` of dimension `dW <= d_par`,
--       `3 * ((m^3 - |Z_0|) - (3*m^2 - (A + B + C)) - dW) >= (m^2 - 3*m - 3) * d_par >= 1 > 0`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RectangularKroneckerSharp.l1_flat_convergence_margin_m_ge_4` from `lean/RectangularKroneckerSharp.lean` (`ARR-2026-33WGXHVSNW9TRRGK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exac", AIRR.SCIENCE record ARR-2026-33WGXHVSNW9TRRGK, https://airr.science/papers/ARR-2026-33WGXHVSNW9TRRGK/ (DOI: 10.5281/zenodo.24731739) — lean/RectangularKroneckerSharp.lean#L303-L325

theorem RectangularKroneckerSharp.l1_flat_convergence_margin_m_ge_4 (m A B C Z0 dpar dW : Int)
    (hm : m ≥ 4) (hdpar : dpar ≥ 1) (hdW : dW ≤ dpar)
    (hZ0 : 3 * Z0 ≤ m * (A + B + C))
    (hpart : 3 * (m * m) - (A + B + C) ≥ m * dpar) :
    3 * ((m * (m * m) - Z0) - (3 * (m * m) - (A + B + C)) - dW) ≥
    (m * m - 3 * m - 3) * dpar ∧ (m * m - 3 * m - 3) * dpar ≥ 1 := by sorry
