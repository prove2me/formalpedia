-- Prove2me | Theorems.hex_66.hex_b1.Thm_TaoFivePrimes_rh_high_height_dirichlet_binning02
-- name    : TaoFivePrimes.rh_high_height_dirichlet_binning02
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T03:46:54.222899+00:00
-- url     : https://prove2.me/theorems/66b1e453-8605-400d-b599-20b5bb8ad8e2
-- title:
--   TaoFivePrimes.rh_high_height_dirichlet_binning02
-- statement:
--   Exact accumulation of24 normalized Taylor coefficients from the proposed128-bit weight components and bin offsets for Dirichlet terms3073 through4608. Each ordinary integer offset power is rounded as in the defined algorithm. This theorem asserts an exact finite equality and requires the separate accepted input-arithmetic and analytic bounds before use in Fourier reconstruction.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_77.hex_49.Def_TaoFivePrimes_RHHighDirichletBinning
import Definitions.hex_d9.hex_ea.Def_TaoFivePrimes_RHHighDirichletValues02
import Definitions.hex_63.hex_79.Def_TaoFivePrimes_RHHighDirichletBins02

theorem TaoFivePrimes.rh_high_height_dirichlet_binning02 :
  RHHighDirichletBinning.bins RHHighDirichletValues02.rows.flatten=
    RHHighDirichletBins02.values.map RHHighDirichletBinning.decode := by sorry
