-- Prove2me | Theorems.hex_61.hex_0b.Thm_FrechetJordanPetzMlsi_thm16_tridiagonal_3x3_charpoly
-- name    : FrechetJordanPetzMlsi.thm16_tridiagonal_3x3_charpoly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:34:18.448295+00:00
-- url     : https://prove2.me/theorems/610bb354-40ea-5e5b-a57b-06719d705479
-- title:
--   Thm16 tridiagonal 3x3 charpoly: Theorem 16: Exact 3x3 tridiagonal characteristic polynomial det(lam*I - T) = lam*(lam^2 - b1^2 - b2^2):
-- statement:
--   Theorem 16: Exact 3x3 tridiagonal characteristic polynomial det(lam*I - T) = lam*(lam^2 - b1^2 - b2^2):
--       For T = [[0, b1, 0], [b1, 0, b2], [0, b2, 0]], expanding the 3x3 determinant gives
--       lam * (lam^2 - b2^2) - b1 * (b1 * lam) = lam * (lam^2 - (b1^2 + b2^2)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm16_tridiagonal_3x3_charpoly` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L183-L188

theorem FrechetJordanPetzMlsi.thm16_tridiagonal_3x3_charpoly (lam b1 b2 : Int) :
    lam * (lam * lam - b2 * b2) - b1 * (b1 * lam) = lam * (lam * lam - (b1 * b1 + b2 * b2)) := by sorry
