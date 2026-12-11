-- Prove2me | Theorems.hex_ce.hex_f4.Thm_FrechetJordanPetzMlsi_thm04_hinf_universal_half_lower_bound
-- name    : FrechetJordanPetzMlsi.thm04_hinf_universal_half_lower_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:33:19.205955+00:00
-- url     : https://prove2.me/theorems/cef483ca-7966-5dd1-aafb-236e24f85acb
-- title:
--   Thm04 hinf universal half lower bound: Theorem 4: Universal Rayleigh lower bound H_inf(tau_0) >= (1/2)*gamma*I for all N >= 2:
-- statement:
--   Theorem 4: Universal Rayleigh lower bound H_inf(tau_0) >= (1/2)*gamma*I for all N >= 2:
--       For any eigenvalues p_j >= 0, p_k >= 0 of tau_0 (scaled by denominator D > 0),
--       the off-diagonal eigenvalue (1/2) + (N/4)*(p_j + p_k) >= 1/2 strictly whenever p_j + p_k > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm04_hinf_universal_half_lower_bound` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L53-L65

theorem FrechetJordanPetzMlsi.thm04_hinf_universal_half_lower_bound (N pj pk D : Int)
    (hN : N >= 2) (hpj : pj >= 0) (hpk : pk >= 0) :
    2 * D + N * (pj + pk) >= 2 * D /\
    (pj + pk > 0 -> 2 * D + N * (pj + pk) > 2 * D) := by sorry
