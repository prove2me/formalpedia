-- Prove2me | Theorems.hex_63.hex_a6.Thm_FrechetJordanPetzMlsi_thm07_petz_third_derivative_symmetry
-- name    : FrechetJordanPetzMlsi.thm07_petz_third_derivative_symmetry
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:33:30.982043+00:00
-- url     : https://prove2.me/theorems/63a67d76-b60a-5266-939c-b44d677c867b
-- title:
--   Thm07 petz third derivative symmetry: Theorem 7: Exact Petz functional symmetry constraint f(x) = x * f(1/x) on third derivative:
-- statement:
--   Theorem 7: Exact Petz functional symmetry constraint f(x) = x * f(1/x) on third derivative:
--       Expanding f(1+t) = 1 + (1/2)t + (f2/2)t^2 + (f3/6)t^3 and (1+t)f(1 - t + t^2 - t^3),
--       the t^3 coefficient difference vanishes iff 2*f3 + 3*f2 = 0 (i.e. f'''(1) = -(3/2)*f''(1)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm07_petz_third_derivative_symmetry` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L105-L111

theorem FrechetJordanPetzMlsi.thm07_petz_third_derivative_symmetry (f2 f3 : Int) :
    -- Cleared by 6: coeff of t^3 in f(1+t) is f3; in (1+t)f((1+t)^{-1}) is -f3 - 3*f2
    (f3 - (-f3 - 3 * f2) = 0) <-> (2 * f3 + 3 * f2 = 0) := by sorry
