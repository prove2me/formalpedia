-- Prove2me | Theorems.hex_83.hex_ab.Thm_ssc_d1_grid_weight_coordinates
-- name    : ssc_d1_grid_weight_coordinates
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:02.29143+00:00
-- url     : https://prove2.me/theorems/83ab03e2-a3ec-57e2-83c3-0e73ca3cc079
-- title:
--   The local and original Hermite weights are one polynomial
-- statement:
--   Evaluating the normalized interpolation polynomial at the origin gives the grid multiplier. Substituting t+2^(a+1)z gives exactly the product of integral affine local factors.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.5, scaled coordinates. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_be.hex_ed.Def_SscLocalJets

theorem ssc_d1_grid_weight_coordinates {a : ℕ} (rep : Ssc.D1.Grid a → ℤ) (lift : ∀ q, (rep q : Ssc.D1.Grid a)=q)
    (u h : ℕ) (t : Ssc.D1.Grid a) :
    (Ssc.D1.gridWeightPoly rep u h t).eval 0 = Ssc.D1.gridWeight rep u h t ∧
    (Ssc.D1.gridWeightPoly rep u h t).comp
      (Polynomial.C (rep t:ℚ)+Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X) =
      Ssc.D1.localGridWeight rep u h t := by sorry
