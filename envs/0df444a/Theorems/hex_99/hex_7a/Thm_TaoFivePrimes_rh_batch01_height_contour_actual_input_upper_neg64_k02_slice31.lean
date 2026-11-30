-- Prove2me | Theorems.hex_99.hex_7a.Thm_TaoFivePrimes_rh_batch01_height_contour_actual_input_upper_neg64_k02_slice31
-- name    : TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k02_slice31
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T16:27:37.461123+00:00
-- url     : https://prove2.me/theorems/997ad14c-939c-46af-8a34-8dc5010a7adc
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k02_slice31
-- statement:
--   Exact chirped input identities and167-bit magnitude bounds for the512 nonzero sparse real-spectrum positions beginning at15872. Ordinary sequential16-entry kernel checks; no analytic, sign, count or RH claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_f0.hex_e0.Def_TaoFivePrimes_RHBatch01ContourInputRUpperNeg64K02
import Definitions.hex_42.hex_2d.Def_TaoFivePrimes_RHBatch01ContourInputIUpperNeg64K02
import Definitions.hex_31.hex_ab.Def_TaoFivePrimes_RHBatch01ContourSpectrumUpperNeg64K02

theorem TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k02_slice31 :
 ∀i:Nat,i<512 →
 RHHighContourVector.raw RHBatch01ContourSpectrumUpperNeg64K02.rows.flatten RHHighFFTArithmeticBase.chirp (15872+i)=
  ((((((RHBatch01ContourInputRUpperNeg64K02.rows[31]?).getD [])[i]?).getD 0:Nat):Int)-2^166,
   (((((RHBatch01ContourInputIUpperNeg64K02.rows[31]?).getD [])[i]?).getD 0:Nat):Int)-2^166) ∧
  ((((RHBatch01ContourInputRUpperNeg64K02.rows[31]?).getD [])[i]?).getD 0)≤2^167 ∧
  ((((RHBatch01ContourInputIUpperNeg64K02.rows[31]?).getD [])[i]?).getD 0)≤2^167 := by sorry
