-- Prove2me | Theorems.hex_66.hex_f4.Thm_TaoFivePrimes_rh_batch01_height_real_input_zero_slice30
-- name    : TaoFivePrimes.rh_batch01_height_real_input_zero_slice30
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T16:24:51.378988+00:00
-- url     : https://prove2.me/theorems/66f44fda-afc2-4d2c-9184-fca0dbfbc1a7
-- title:
--   TaoFivePrimes.rh_batch01_height_real_input_zero_slice30
-- statement:
--   Exact chirped input identities and167-bit magnitude bounds for the512 nonzero sparse real-spectrum positions beginning at15360. Ordinary sequential16-entry kernel checks; no analytic, sign, count or RH claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_1a.hex_ee.Def_TaoFivePrimes_RHBatch01ContourInputRRealZero
import Definitions.hex_0f.hex_b2.Def_TaoFivePrimes_RHBatch01ContourInputIRealZero
import Definitions.hex_84.hex_b7.Def_TaoFivePrimes_RHBatch01RealSpectrumZero

theorem TaoFivePrimes.rh_batch01_height_real_input_zero_slice30 :
 ∀i:Nat,i<512 →
 RHHighContourVector.raw RHBatch01RealSpectrumZero.rows.flatten RHHighFFTArithmeticBase.chirp (15360+i)=
  ((((((RHBatch01ContourInputRRealZero.rows[30]?).getD [])[i]?).getD 0:Nat):Int)-2^166,
   (((((RHBatch01ContourInputIRealZero.rows[30]?).getD [])[i]?).getD 0:Nat):Int)-2^166) ∧
  ((((RHBatch01ContourInputRRealZero.rows[30]?).getD [])[i]?).getD 0)≤2^167 ∧
  ((((RHBatch01ContourInputIRealZero.rows[30]?).getD [])[i]?).getD 0)≤2^167 := by sorry
