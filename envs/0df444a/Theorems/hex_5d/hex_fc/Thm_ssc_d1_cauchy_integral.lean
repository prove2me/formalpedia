-- Prove2me | Theorems.hex_5d.hex_fc.Thm_ssc_d1_cauchy_integral
-- name    : ssc_d1_cauchy_integral
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:31.380537+00:00
-- url     : https://prove2.me/theorems/5dfcc13c-4e3d-5c33-a4d4-d820724f13f6
-- title:
--   Locally shifted Cauchy entries have an odd common denominator
-- statement:
--   For every evaluation node and every omitted factor on the complete dyadic grid, the locally shifted normalized Cauchy polynomial has coefficients in the rationals localized at two. A single odd integer clears all of its coefficients at once. This certifies the algebraic integrality assertion for the local weights; evaluation on a Turing machine is a separate part of Theorem D.1.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.4, coefficients of the locally shifted Cauchy entries. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_b5.hex_70.Def_SscGrid

theorem ssc_d1_cauchy_integral (a : ℕ) (b t r : Ssc.D1.Grid a) :
    ∃ d : ℤ, Odd d ∧ ∃ F : Polynomial ℤ,
      Polynomial.C (d:ℚ) * Ssc.D1.shiftedWeight b t r = F.map (Int.castRingHom ℚ) := by sorry
