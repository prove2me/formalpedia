-- Prove2me | Theorems.hex_88.hex_37.Thm_ssc_d1_cauchy_identity
-- name    : ssc_d1_cauchy_identity
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:24.054768+00:00
-- url     : https://prove2.me/theorems/883729cd-5237-5506-99bd-013db882b688
-- title:
--   The Cauchy deformation specializes to the identity matrix at zero
-- statement:
--   For a finite grid containing zero, evaluate the polynomial formed by removing the displacement factor from the grid product and dividing by its derivative at zero. The value is one at displacement zero and zero at every nonzero displacement. Thus the packet Cauchy matrix restricts to the identity on the original ports.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Section D.4.3, Cauchy deformation. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_3c.hex_0b.Def_SscDeformation

theorem ssc_d1_cauchy_identity (S : Finset ℤ) (origin : 0 ∈ S) (δ : ℤ) :
    (Ssc.D1.cauchyWeight S δ).eval 0 = if δ = 0 then 1 else 0 := by sorry
