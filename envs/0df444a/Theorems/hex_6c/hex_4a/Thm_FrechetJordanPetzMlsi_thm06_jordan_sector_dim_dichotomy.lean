-- Prove2me | Theorems.hex_6c.hex_4a.Thm_FrechetJordanPetzMlsi_thm06_jordan_sector_dim_dichotomy
-- name    : FrechetJordanPetzMlsi.thm06_jordan_sector_dim_dichotomy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:33:25.283009+00:00
-- url     : https://prove2.me/theorems/6c4a0c7e-5d3d-5bfe-92e6-6ad4661612ee
-- title:
--   Thm06 jordan sector dim dichotomy: Theorem 6: Exact dimension vanishing of the orthogonal pure-state Jordan sector at N = 2:
-- statement:
--   Theorem 6: Exact dimension vanishing of the orthogonal pure-state Jordan sector at N = 2:
--       dim(V_{perp,0}) = (N - 1)^2 - 1 = N*(N - 2) equals 0 iff N = 2 (for N >= 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm06_jordan_sector_dim_dichotomy` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L90-L103

theorem FrechetJordanPetzMlsi.thm06_jordan_sector_dim_dichotomy (N : Int) (hN : N >= 2) :
    (N - 1) * (N - 1) - 1 = N * (N - 2) /\
    ((N * (N - 2) = 0) <-> N = 2) := by sorry
