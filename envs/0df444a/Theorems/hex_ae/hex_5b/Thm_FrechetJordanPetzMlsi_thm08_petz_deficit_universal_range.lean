-- Prove2me | Theorems.hex_ae.hex_5b.Thm_FrechetJordanPetzMlsi_thm08_petz_deficit_universal_range
-- name    : FrechetJordanPetzMlsi.thm08_petz_deficit_universal_range
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:33:37.353273+00:00
-- url     : https://prove2.me/theorems/ae5bb5a7-47d1-5830-b67d-d1b0687ff6bc
-- title:
--   Thm08 petz deficit universal range: Theorem 8: Exact N=2 Petz persistent deficit range from Petz bounds -1/2 <= f''(1) <= 0:
-- statement:
--   Theorem 8: Exact N=2 Petz persistent deficit range from Petz bounds -1/2 <= f''(1) <= 0:
--       With f2 = n / (2*d) satisfying -d <= n <= 0 (d > 0), the deficit coeff c_f = 1/2 + f2
--       satisfies 0 <= (d + n) <= d, i.e. 0 <= c_f <= 1/2, saturating 0 at HARM and 1/2 at SLD.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm08_petz_deficit_universal_range` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L113-L118

theorem FrechetJordanPetzMlsi.thm08_petz_deficit_universal_range (n d : Int) (hlo : -d <= n) (hhi : n <= 0) :
    0 <= d + n /\ d + n <= d /\ ((d + n = 0) <-> n = -d) /\ ((d + n = d) <-> n = 0) := by sorry
