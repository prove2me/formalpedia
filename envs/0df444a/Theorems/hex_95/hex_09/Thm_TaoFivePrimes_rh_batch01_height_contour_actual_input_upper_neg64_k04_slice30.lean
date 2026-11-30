-- Prove2me | Theorems.hex_95.hex_09.Thm_TaoFivePrimes_rh_batch01_height_contour_actual_input_upper_neg64_k04_slice30
-- name    : TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k04_slice30
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T16:04:06.225717+00:00
-- url     : https://prove2.me/theorems/9509e893-4282-4996-8ba8-55aa03241136
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k04_slice30
-- statement:
--   Exact chirped input identities and167-bit magnitude bounds for the512 nonzero sparse real-spectrum positions beginning at15360. Ordinary sequential16-entry kernel checks; no analytic, sign, count or RH claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_d0.hex_c8.Def_TaoFivePrimes_RHBatch01ContourInputRUpperNeg64K04
import Definitions.hex_f8.hex_1e.Def_TaoFivePrimes_RHBatch01ContourInputIUpperNeg64K04
import Definitions.hex_77.hex_cb.Def_TaoFivePrimes_RHBatch01ContourSpectrumUpperNeg64K04

theorem TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k04_slice30 :
 ∀i:Nat,i<512 →
 RHHighContourVector.raw RHBatch01ContourSpectrumUpperNeg64K04.rows.flatten RHHighFFTArithmeticBase.chirp (15360+i)=
  ((((((RHBatch01ContourInputRUpperNeg64K04.rows[30]?).getD [])[i]?).getD 0:Nat):Int)-2^166,
   (((((RHBatch01ContourInputIUpperNeg64K04.rows[30]?).getD [])[i]?).getD 0:Nat):Int)-2^166) ∧
  ((((RHBatch01ContourInputRUpperNeg64K04.rows[30]?).getD [])[i]?).getD 0)≤2^167 ∧
  ((((RHBatch01ContourInputIUpperNeg64K04.rows[30]?).getD [])[i]?).getD 0)≤2^167 := by sorry
