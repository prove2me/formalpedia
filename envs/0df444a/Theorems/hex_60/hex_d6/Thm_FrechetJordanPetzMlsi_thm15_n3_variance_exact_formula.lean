-- Prove2me | Theorems.hex_60.hex_d6.Thm_FrechetJordanPetzMlsi_thm15_n3_variance_exact_formula
-- name    : FrechetJordanPetzMlsi.thm15_n3_variance_exact_formula
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:35:47.158567+00:00
-- url     : https://prove2.me/theorems/60d6b8a6-184c-5454-9cf3-f30e3be80fe3
-- title:
--   Thm15 n3 variance exact formula: Theorem 15: Exact variance formula for 3-level diagonal Hamiltonian H = diag(0, 1, a):
-- statement:
--   Theorem 15: Exact variance formula for 3-level diagonal Hamiltonian H = diag(0, 1, a):
--       9 * Var(0, 1, a) = 3*(1 + a^2) - (1 + a)^2 = 2*(a^2 - a + 1) > 0 for all a in Z.
--       Check benchmarks: a=2 -> 6/9 = 2/3, a=4 -> 26/9, a=5 -> 42/9 = 14/3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm15_n3_variance_exact_formula` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L173-L181

theorem FrechetJordanPetzMlsi.thm15_n3_variance_exact_formula (a : Int) :
    3 * (1 + a * a) - (1 + a) * (1 + a) = 2 * (a * a - a + 1) /\
    2 * (a * a - a + 1) >= 2 := by sorry
