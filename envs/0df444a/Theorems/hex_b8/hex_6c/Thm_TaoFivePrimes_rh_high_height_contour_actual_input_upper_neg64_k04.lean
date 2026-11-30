-- Prove2me | Theorems.hex_b8.hex_6c.Thm_TaoFivePrimes_rh_high_height_contour_actual_input_upper_neg64_k04
-- name    : TaoFivePrimes.rh_high_height_contour_actual_input_upper_neg64_k04
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T07:10:36.853677+00:00
-- url     : https://prove2.me/theorems/b86c58e8-405b-4164-a026-4e78afe646c3
-- title:
--   TaoFivePrimes.rh_high_height_contour_actual_input_upper_neg64_k04
-- statement:
--   Exact input identities and integer magnitude bounds for all16384 proposed contour FFT inputs, checked in sequential16-entry blocks. A separate analytic spectrum enclosure and DFT soundness theorem are required for any sign, winding or zero-count claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_09.hex_fc.Def_TaoFivePrimes_RHHighContourInputRUpperNeg64K04
import Definitions.hex_11.hex_60.Def_TaoFivePrimes_RHHighContourInputIUpperNeg64K04
import Definitions.hex_c0.hex_d7.Def_TaoFivePrimes_RHHighContourSpectrumUpperNeg64K04

theorem TaoFivePrimes.rh_high_height_contour_actual_input_upper_neg64_k04 :
 ∀ i : Nat,i<16384 →
 RHHighContourVector.raw RHHighContourSpectrumUpperNeg64K04.rows.flatten RHHighFFTArithmeticBase.chirp i=
  (((((RHHighContourInputRUpperNeg64K04.rows[i/512]?).getD [])[i%512]?).getD 0:Int)-2^166,
   ((((RHHighContourInputIUpperNeg64K04.rows[i/512]?).getD [])[i%512]?).getD 0:Int)-2^166) ∧
  ((((RHHighContourInputRUpperNeg64K04.rows[i/512]?).getD [])[i%512]?).getD 0)≤2^167 ∧
  ((((RHHighContourInputIUpperNeg64K04.rows[i/512]?).getD [])[i%512]?).getD 0)≤2^167 := by sorry
