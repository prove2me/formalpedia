-- Prove2me | Theorems.hex_8c.hex_66.Thm_TaoFivePrimes_rh_batch01_height_contour_actual_input_upper_neg64_k05_slice01
-- name    : TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k05_slice01
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T09:10:40.347572+00:00
-- url     : https://prove2.me/theorems/8c6691ea-a798-42f2-82db-1f2c2b9c125a
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k05_slice01
-- statement:
--   Exact chirped input identities and167-bit magnitude bounds for the512 nonzero sparse real-spectrum positions beginning at512. Ordinary sequential16-entry kernel checks; no analytic, sign, count or RH claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_f4.hex_39.Def_TaoFivePrimes_RHBatch01ContourInputRUpperNeg64K05
import Definitions.hex_ec.hex_23.Def_TaoFivePrimes_RHBatch01ContourInputIUpperNeg64K05
import Definitions.hex_b3.hex_c7.Def_TaoFivePrimes_RHBatch01ContourSpectrumUpperNeg64K05

theorem TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k05_slice01 :
 ∀i:Nat,i<512 →
 RHHighContourVector.raw RHBatch01ContourSpectrumUpperNeg64K05.rows.flatten RHHighFFTArithmeticBase.chirp (512+i)=
  ((((((RHBatch01ContourInputRUpperNeg64K05.rows[1]?).getD [])[i]?).getD 0:Nat):Int)-2^166,
   (((((RHBatch01ContourInputIUpperNeg64K05.rows[1]?).getD [])[i]?).getD 0:Nat):Int)-2^166) ∧
  ((((RHBatch01ContourInputRUpperNeg64K05.rows[1]?).getD [])[i]?).getD 0)≤2^167 ∧
  ((((RHBatch01ContourInputIUpperNeg64K05.rows[1]?).getD [])[i]?).getD 0)≤2^167 := by sorry
