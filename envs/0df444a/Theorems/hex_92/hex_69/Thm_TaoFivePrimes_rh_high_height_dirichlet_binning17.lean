-- Prove2me | Theorems.hex_92.hex_69.Thm_TaoFivePrimes_rh_high_height_dirichlet_binning17
-- name    : TaoFivePrimes.rh_high_height_dirichlet_binning17
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T05:12:47.955631+00:00
-- url     : https://prove2.me/theorems/9269f134-a286-4fe8-99ee-b49d587ac5c9
-- title:
--   TaoFivePrimes.rh_high_height_dirichlet_binning17
-- statement:
--   Exact accumulation of24 normalized Taylor coefficients from the proposed128-bit weight components and bin offsets for Dirichlet terms26113 through27648. Each ordinary integer offset power is rounded as in the defined algorithm. This theorem asserts an exact finite equality and requires the separate accepted input-arithmetic and analytic bounds before use in Fourier reconstruction.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_77.hex_49.Def_TaoFivePrimes_RHHighDirichletBinning
import Definitions.hex_6a.hex_1d.Def_TaoFivePrimes_RHHighDirichletValues17
import Definitions.hex_58.hex_4d.Def_TaoFivePrimes_RHHighDirichletBins17

theorem TaoFivePrimes.rh_high_height_dirichlet_binning17 :
  RHHighDirichletBinning.bins RHHighDirichletValues17.rows.flatten=
    RHHighDirichletBins17.values.map RHHighDirichletBinning.decode := by sorry
