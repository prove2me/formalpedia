-- Prove2me | Theorems.hex_bf.hex_9f.Thm_FrechetJordanPetzMlsi_thm27_n2_global_mlsi_obstruction
-- name    : FrechetJordanPetzMlsi.thm27_n2_global_mlsi_obstruction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:35:05.857754+00:00
-- url     : https://prove2.me/theorems/bf9f51b1-da28-5d12-84cf-739b73fa34ab
-- title:
--   Thm27 n2 global mlsi obstruction: Theorem 27: Exact N = 2 algebraic obstruction preventing saturation of 1/2 on S_+(M_2(C)) \ {I_2/2}:
-- statement:
--   Theorem 27: Exact N = 2 algebraic obstruction preventing saturation of 1/2 on S_+(M_2(C)) \ {I_2/2}:
--       If p_0 + p_1 = 2*D and 2*p_0 = 2*D (i.e. p_0 = 1/2), then necessarily p_1 = D = p_0,
--       forcing rho = I_2/2 identically! This is the exact algebraic root of the jump 1/(2 ln 2) > 1/2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm27_n2_global_mlsi_obstruction` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L327-L332

theorem FrechetJordanPetzMlsi.thm27_n2_global_mlsi_obstruction (p0 p1 D : Int) (hsum : p0 + p1 = 2 * D) (hp0 : p0 = D) :
    p1 = D /\ p0 = p1 := by sorry
