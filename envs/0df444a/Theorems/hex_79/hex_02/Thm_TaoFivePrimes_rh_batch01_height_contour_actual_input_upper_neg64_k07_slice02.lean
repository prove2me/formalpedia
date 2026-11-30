-- Prove2me | Theorems.hex_79.hex_02.Thm_TaoFivePrimes_rh_batch01_height_contour_actual_input_upper_neg64_k07_slice02
-- name    : TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k07_slice02
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T10:53:36.505739+00:00
-- url     : https://prove2.me/theorems/7902f00e-bf61-4182-a870-561d35d577b7
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k07_slice02
-- statement:
--   Exact chirped input identities and167-bit magnitude bounds for the1 nonzero sparse real-spectrum positions beginning at1024. Ordinary sequential16-entry kernel checks; no analytic, sign, count or RH claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_a6.hex_04.Def_TaoFivePrimes_RHBatch01ContourInputRUpperNeg64K07
import Definitions.hex_63.hex_97.Def_TaoFivePrimes_RHBatch01ContourInputIUpperNeg64K07
import Definitions.hex_95.hex_7e.Def_TaoFivePrimes_RHBatch01ContourSpectrumUpperNeg64K07

theorem TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k07_slice02 :
 ∀i:Nat,i<1 →
 RHHighContourVector.raw RHBatch01ContourSpectrumUpperNeg64K07.rows.flatten RHHighFFTArithmeticBase.chirp (1024+i)=
  ((((((RHBatch01ContourInputRUpperNeg64K07.rows[2]?).getD [])[i]?).getD 0:Nat):Int)-2^166,
   (((((RHBatch01ContourInputIUpperNeg64K07.rows[2]?).getD [])[i]?).getD 0:Nat):Int)-2^166) ∧
  ((((RHBatch01ContourInputRUpperNeg64K07.rows[2]?).getD [])[i]?).getD 0)≤2^167 ∧
  ((((RHBatch01ContourInputIUpperNeg64K07.rows[2]?).getD [])[i]?).getD 0)≤2^167 := by sorry
