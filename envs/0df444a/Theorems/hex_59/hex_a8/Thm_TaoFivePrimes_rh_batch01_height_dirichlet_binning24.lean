-- Prove2me | Theorems.hex_59.hex_a8.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_binning24
-- name    : TaoFivePrimes.rh_batch01_height_dirichlet_binning24
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T20:24:52.477204+00:00
-- url     : https://prove2.me/theorems/59a8eb04-da47-4602-a462-648ff9f1f31b
-- title:
--   TaoFivePrimes.rh_batch01_height_dirichlet_binning24
-- statement:
--   Exact accumulation of24 normalized Taylor coefficients from the proposed128-bit weight components and bin offsets for Dirichlet terms36865 through38400. Each ordinary integer offset power is rounded as in the defined algorithm. This theorem asserts an exact finite equality and requires the separate accepted input-arithmetic and analytic bounds before use in Fourier reconstruction.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_77.hex_49.Def_TaoFivePrimes_RHHighDirichletBinning
import Definitions.hex_ae.hex_f3.Def_TaoFivePrimes_RHBatch01DirichletValues24
import Definitions.hex_55.hex_94.Def_TaoFivePrimes_RHBatch01DirichletBins24

theorem TaoFivePrimes.rh_batch01_height_dirichlet_binning24 :
  RHHighDirichletBinning.bins RHBatch01DirichletValues24.rows.flatten=
    RHBatch01DirichletBins24.values.map RHHighDirichletBinning.decode := by sorry
