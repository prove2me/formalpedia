-- Prove2me | Theorems.hex_63.hex_1f.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation08
-- name    : TaoFivePrimes.rh_batch01_height_zeta_correlation08
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T13:18:42.727704+00:00
-- url     : https://prove2.me/theorems/631fb015-7dd8-4b49-a5ce-1034b5bc0642
-- title:
--   TaoFivePrimes.rh_batch01_height_zeta_correlation08
-- statement:
--   Exact verification of1025 unrounded complex binned correlations for Taylor order8, using the proposed128-bit global bin coefficients and proposed80-bit gamma DFT values. Three packed272-bit integer convolutions, unbiased with verified sums, are compared with the complete proposed output list. The gamma input magnitudes are also checked. This exact finite arithmetic theorem needs the separate binning, gamma-DFT soundness and analytic-error proofs before use in signs, a count or RH.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_4f.hex_ea.Def_TaoFivePrimes_RHBatch01ZetaCorrelation
import Definitions.hex_54.hex_06.Def_TaoFivePrimes_RHBatch01FFTPositive08
import Definitions.hex_80.hex_bd.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput08

theorem TaoFivePrimes.rh_batch01_height_zeta_correlation08 :
  RHBatch01ZetaCorrelation.output 8 RHBatch01FFTPositive08.rows.flatten=
    RHBatch01ZetaCorrelation.decode RHBatch01ZetaCorrelationOutput08.rows.flatten ∧
  ∀ j:Nat,j<1954 → |(RHBatch01ZetaCorrelation.sample RHBatch01FFTPositive08.rows.flatten j).1|≤(2:Int)^100 ∧
    |(RHBatch01ZetaCorrelation.sample RHBatch01FFTPositive08.rows.flatten j).2|≤(2:Int)^100 := by sorry
