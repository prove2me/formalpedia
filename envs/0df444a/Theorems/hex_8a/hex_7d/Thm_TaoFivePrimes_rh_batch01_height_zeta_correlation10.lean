-- Prove2me | Theorems.hex_8a.hex_7d.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation10
-- name    : TaoFivePrimes.rh_batch01_height_zeta_correlation10
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T13:56:07.416987+00:00
-- url     : https://prove2.me/theorems/8a7d1945-6d91-42b5-8de1-f2f7e0e8b28f
-- title:
--   TaoFivePrimes.rh_batch01_height_zeta_correlation10
-- statement:
--   Exact verification of1025 unrounded complex binned correlations for Taylor order10, using the proposed128-bit global bin coefficients and proposed80-bit gamma DFT values. Three packed272-bit integer convolutions, unbiased with verified sums, are compared with the complete proposed output list. The gamma input magnitudes are also checked. This exact finite arithmetic theorem needs the separate binning, gamma-DFT soundness and analytic-error proofs before use in signs, a count or RH.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_4f.hex_ea.Def_TaoFivePrimes_RHBatch01ZetaCorrelation
import Definitions.hex_cd.hex_0a.Def_TaoFivePrimes_RHBatch01FFTPositive10
import Definitions.hex_70.hex_8f.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput10

theorem TaoFivePrimes.rh_batch01_height_zeta_correlation10 :
  RHBatch01ZetaCorrelation.output 10 RHBatch01FFTPositive10.rows.flatten=
    RHBatch01ZetaCorrelation.decode RHBatch01ZetaCorrelationOutput10.rows.flatten ∧
  ∀ j:Nat,j<1954 → |(RHBatch01ZetaCorrelation.sample RHBatch01FFTPositive10.rows.flatten j).1|≤(2:Int)^100 ∧
    |(RHBatch01ZetaCorrelation.sample RHBatch01FFTPositive10.rows.flatten j).2|≤(2:Int)^100 := by sorry
