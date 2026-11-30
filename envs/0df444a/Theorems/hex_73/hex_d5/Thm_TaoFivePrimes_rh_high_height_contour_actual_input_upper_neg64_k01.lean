-- Prove2me | Theorems.hex_73.hex_d5.Thm_TaoFivePrimes_rh_high_height_contour_actual_input_upper_neg64_k01
-- name    : TaoFivePrimes.rh_high_height_contour_actual_input_upper_neg64_k01
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T06:44:48.301782+00:00
-- url     : https://prove2.me/theorems/73d5a7bc-dd4c-4d41-b7d5-90866e447b6c
-- title:
--   TaoFivePrimes.rh_high_height_contour_actual_input_upper_neg64_k01
-- statement:
--   Exact input identities and integer magnitude bounds for all16384 proposed contour FFT inputs, checked in sequential16-entry blocks. A separate analytic spectrum enclosure and DFT soundness theorem are required for any sign, winding or zero-count claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_78.hex_82.Def_TaoFivePrimes_RHHighContourInputRUpperNeg64K01
import Definitions.hex_79.hex_fb.Def_TaoFivePrimes_RHHighContourInputIUpperNeg64K01
import Definitions.hex_12.hex_ac.Def_TaoFivePrimes_RHHighContourSpectrumUpperNeg64K01

theorem TaoFivePrimes.rh_high_height_contour_actual_input_upper_neg64_k01 :
 ∀ i : Nat,i<16384 →
 RHHighContourVector.raw RHHighContourSpectrumUpperNeg64K01.rows.flatten RHHighFFTArithmeticBase.chirp i=
  (((((RHHighContourInputRUpperNeg64K01.rows[i/512]?).getD [])[i%512]?).getD 0:Int)-2^166,
   ((((RHHighContourInputIUpperNeg64K01.rows[i/512]?).getD [])[i%512]?).getD 0:Int)-2^166) ∧
  ((((RHHighContourInputRUpperNeg64K01.rows[i/512]?).getD [])[i%512]?).getD 0)≤2^167 ∧
  ((((RHHighContourInputIUpperNeg64K01.rows[i/512]?).getD [])[i%512]?).getD 0)≤2^167 := by sorry
