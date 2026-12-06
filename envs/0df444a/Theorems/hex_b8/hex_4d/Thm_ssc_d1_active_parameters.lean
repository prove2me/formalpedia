-- Prove2me | Theorems.hex_b8.hex_4d.Thm_ssc_d1_active_parameters
-- name    : ssc_d1_active_parameters
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:27.872378+00:00
-- url     : https://prove2.me/theorems/b84d9b4b-cc5c-5369-9561-96415992ca27
-- title:
--   The actual tapered widths remain large at every active depth
-- statement:
--   With the source's integer cutoff and taper denominator, the shrink invariant at any active call bounds eight to the depth by C times the square root of the logarithmic size. An explicit threshold implies u_d is positive and u_d^5 is at least lambda^4. The cumulative packet logarithm is at most four times the initial quotient.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.2, active parameter bounds. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_d8.hex_0b.Def_SscParameters

theorem ssc_d1_active_parameters (s L M C depth : ℕ) (hC : 0<C)
    (large : (2*Ssc.D1.taperDenominator)^30*C^10 ≤ L)
    (active : Ssc.D1.leafThreshold s L < M) (shrink : M*8^depth ≤ C*s) :
    8^depth ≤ C*L.sqrt ∧
      0<Ssc.D1.phaseWidth L depth ∧ L^4≤(Ssc.D1.phaseWidth L depth)^5 ∧
      Ssc.D1.packetLogSize L depth ≤ 4*(L/Ssc.D1.taperDenominator) := by sorry
