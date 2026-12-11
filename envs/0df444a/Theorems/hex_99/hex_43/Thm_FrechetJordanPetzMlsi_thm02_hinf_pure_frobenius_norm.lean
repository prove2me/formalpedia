-- Prove2me | Theorems.hex_99.hex_43.Thm_FrechetJordanPetzMlsi_thm02_hinf_pure_frobenius_norm
-- name    : FrechetJordanPetzMlsi.thm02_hinf_pure_frobenius_norm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:33:07.335108+00:00
-- url     : https://prove2.me/theorems/9943de70-4e06-51e3-9e37-68bdf405d170
-- title:
--   Thm02 hinf pure frobenius norm: Theorem 2: Exact squared Frobenius norm Tr(H_inf(|psi><psi|)^2) for all N >= 2:
-- statement:
--   Theorem 2: Exact squared Frobenius norm Tr(H_inf(|psi><psi|)^2) for all N >= 2:
--       Cleared by 16: 4*(N^2 - 2N) + 2*(N - 1)*(N + 2)^2 + 4*N^2 = 2*(N^3 + 7*N^2 - 4*N - 4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm02_hinf_pure_frobenius_norm` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L36-L41

theorem FrechetJordanPetzMlsi.thm02_hinf_pure_frobenius_norm (N : Int) :
    4 * (N * N - 2 * N) + 2 * (N - 1) * (N + 2) * (N + 2) + 4 * N * N
    = 2 * (N * N * N + 7 * N * N - 4 * N - 4) := by sorry
