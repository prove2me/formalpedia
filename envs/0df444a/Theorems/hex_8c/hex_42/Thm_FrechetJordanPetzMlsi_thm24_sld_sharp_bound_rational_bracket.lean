-- Prove2me | Theorems.hex_8c.hex_42.Thm_FrechetJordanPetzMlsi_thm24_sld_sharp_bound_rational_bracket
-- name    : FrechetJordanPetzMlsi.thm24_sld_sharp_bound_rational_bracket
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:34:54.03329+00:00
-- url     : https://prove2.me/theorems/8c424957-3a6e-5e6a-bd13-9af865b00171
-- title:
--   Thm24 sld sharp bound rational bracket: Theorem 24: Exact rational bracket 422/1000 < 1 - 1/sqrt(3) < 423/1000:
-- statement:
--   Theorem 24: Exact rational bracket 422/1000 < 1 - 1/sqrt(3) < 423/1000:
--       Equivalent to 577/1000 < 1/sqrt(3) < 578/1000 <=> 3 * 577^2 < 1000^2 < 3 * 578^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm24_sld_sharp_bound_rational_bracket` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L291-L296

theorem FrechetJordanPetzMlsi.thm24_sld_sharp_bound_rational_bracket :
    (3 * 577 * 577 < (1000 * 1000 : Int)) /\ ((1000 * 1000 : Int) < 3 * 578 * 578) /\
    (1000 - 578 = (422 : Int)) /\ (1000 - 577 = (423 : Int)) := by sorry
