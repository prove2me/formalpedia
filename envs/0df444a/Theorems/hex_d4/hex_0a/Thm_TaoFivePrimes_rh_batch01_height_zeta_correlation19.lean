-- Prove2me | Theorems.hex_d4.hex_0a.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation19
-- name    : TaoFivePrimes.rh_batch01_height_zeta_correlation19
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T14:45:51.355312+00:00
-- url     : https://prove2.me/theorems/d40a6051-5216-4c13-aa03-e5ea36f4fe5a
-- title:
--   TaoFivePrimes.rh_batch01_height_zeta_correlation19
-- statement:
--   Exact verification of1025 unrounded complex binned correlations for Taylor order19, using the proposed128-bit global bin coefficients and proposed80-bit gamma DFT values. Three packed272-bit integer convolutions, unbiased with verified sums, are compared with the complete proposed output list. The gamma input magnitudes are also checked. This exact finite arithmetic theorem needs the separate binning, gamma-DFT soundness and analytic-error proofs before use in signs, a count or RH.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_4f.hex_ea.Def_TaoFivePrimes_RHBatch01ZetaCorrelation
import Definitions.hex_2e.hex_40.Def_TaoFivePrimes_RHBatch01FFTPositive19
import Definitions.hex_fb.hex_3e.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput19

theorem TaoFivePrimes.rh_batch01_height_zeta_correlation19 :
  RHBatch01ZetaCorrelation.output 19 RHBatch01FFTPositive19.rows.flatten=
    RHBatch01ZetaCorrelation.decode RHBatch01ZetaCorrelationOutput19.rows.flatten ∧
  ∀ j:Nat,j<1954 → |(RHBatch01ZetaCorrelation.sample RHBatch01FFTPositive19.rows.flatten j).1|≤(2:Int)^100 ∧
    |(RHBatch01ZetaCorrelation.sample RHBatch01FFTPositive19.rows.flatten j).2|≤(2:Int)^100 := by sorry
