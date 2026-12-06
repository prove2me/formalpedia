-- Prove2me | Theorems.hex_8c.hex_80.Thm_ssc_d1_integral_port
-- name    : ssc_d1_integral_port
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:52.026247+00:00
-- url     : https://prove2.me/theorems/8c80c28f-9838-5bbe-a040-0491d22ecc33
-- title:
--   The stored integral port polynomial is exactly the source kernel
-- statement:
--   Mapping the selected integral representative for an actual port into the rationals gives the locally shifted Cauchy weight with the specified omitted factor.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.3, Lemma D.4. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_86.hex_3d.Def_SscSampleValue

theorem ssc_d1_integral_port {a : ℕ} (b t r : Ssc.D1.Grid a) :
    (Ssc.D1.integralPortShift b t (some r)).map Ssc.D1.dyadicIntegers.subtype =
      Ssc.D1.shiftedWeight b (b+t) r := by sorry
