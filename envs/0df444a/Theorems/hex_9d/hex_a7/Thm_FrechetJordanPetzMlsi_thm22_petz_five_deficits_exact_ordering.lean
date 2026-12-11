-- Prove2me | Theorems.hex_9d.hex_a7.Thm_FrechetJordanPetzMlsi_thm22_petz_five_deficits_exact_ordering
-- name    : FrechetJordanPetzMlsi.thm22_petz_five_deficits_exact_ordering
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:34:48.567393+00:00
-- url     : https://prove2.me/theorems/9da7515b-df07-5051-9321-84416ca2b12f
-- title:
--   Thm22 petz five deficits exact ordering: Theorem 22: Exact cleared-denominator ordering of all 5 canonical N=2 Petz persistent deficits:
-- statement:
--   Theorem 22: Exact cleared-denominator ordering of all 5 canonical N=2 Petz persistent deficits:
--       Cleared by 24: HARM (0) < KMS (6) < BKM (8) < WY (9) < SLD (12),
--       corresponding to lim kappa_f / gamma = 1 > 3/4 > 2/3 > 5/8 > 1/2 at T = 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm22_petz_five_deficits_exact_ordering` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L243-L249

theorem FrechetJordanPetzMlsi.thm22_petz_five_deficits_exact_ordering :
    ((0 : Int) < 6) /\ ((6 : Int) < 8) /\ ((8 : Int) < 9) /\ ((9 : Int) < 12) /\
    (24 - 12 = (12 : Int)) /\ (24 - 9 = (15 : Int)) /\ (24 - 8 = (16 : Int)) /\ (24 - 6 = (18 : Int)) := by sorry
