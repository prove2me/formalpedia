-- Prove2me | Theorems.hex_b5.hex_1f.Thm_TaoFivePrimes_rh_batch01_height_contour_actual_input_upper_neg64_k02_slice00
-- name    : TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k02_slice00
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T22:37:49.314248+00:00
-- url     : https://prove2.me/theorems/b51ffaef-fb33-4234-877a-48769c33c42a
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k02_slice00
-- statement:
--   Exact chirped input identities and167-bit magnitude bounds for the512 nonzero sparse real-spectrum positions beginning at0. Ordinary sequential16-entry kernel checks; no analytic, sign, count or RH claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_f0.hex_e0.Def_TaoFivePrimes_RHBatch01ContourInputRUpperNeg64K02
import Definitions.hex_42.hex_2d.Def_TaoFivePrimes_RHBatch01ContourInputIUpperNeg64K02
import Definitions.hex_31.hex_ab.Def_TaoFivePrimes_RHBatch01ContourSpectrumUpperNeg64K02

theorem TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k02_slice00 :
 ∀i:Nat,i<512 →
 RHHighContourVector.raw RHBatch01ContourSpectrumUpperNeg64K02.rows.flatten RHHighFFTArithmeticBase.chirp (0+i)=
  ((((((RHBatch01ContourInputRUpperNeg64K02.rows[0]?).getD [])[i]?).getD 0:Nat):Int)-2^166,
   (((((RHBatch01ContourInputIUpperNeg64K02.rows[0]?).getD [])[i]?).getD 0:Nat):Int)-2^166) ∧
  ((((RHBatch01ContourInputRUpperNeg64K02.rows[0]?).getD [])[i]?).getD 0)≤2^167 ∧
  ((((RHBatch01ContourInputIUpperNeg64K02.rows[0]?).getD [])[i]?).getD 0)≤2^167 := by sorry
