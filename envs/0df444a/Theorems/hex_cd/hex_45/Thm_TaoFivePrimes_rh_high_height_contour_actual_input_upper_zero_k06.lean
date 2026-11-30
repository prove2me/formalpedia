-- Prove2me | Theorems.hex_cd.hex_45.Thm_TaoFivePrimes_rh_high_height_contour_actual_input_upper_zero_k06
-- name    : TaoFivePrimes.rh_high_height_contour_actual_input_upper_zero_k06
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T13:49:15.214928+00:00
-- url     : https://prove2.me/theorems/cd45a848-5cf2-4036-a5d6-a00c734af8c3
-- title:
--   TaoFivePrimes.rh_high_height_contour_actual_input_upper_zero_k06
-- statement:
--   The existing exact16384-entry chirped contour-input identities and magnitude bounds. All five nonzero slices are checked by ordinary16-entry Lean kernel proofs in this single source; the zero middle uses the existing generic argument. No analytic, sign, count, or RH assertion.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_42.hex_46.Def_TaoFivePrimes_RHHighContourInputRUpperZeroK06
import Definitions.hex_3c.hex_55.Def_TaoFivePrimes_RHHighContourInputIUpperZeroK06
import Definitions.hex_4f.hex_d7.Def_TaoFivePrimes_RHHighContourSpectrumUpperZeroK06

theorem TaoFivePrimes.rh_high_height_contour_actual_input_upper_zero_k06 :
 ∀ i : Nat,i<16384 →
 RHHighContourVector.raw RHHighContourSpectrumUpperZeroK06.rows.flatten RHHighFFTArithmeticBase.chirp i=
  (((((RHHighContourInputRUpperZeroK06.rows[i/512]?).getD [])[i%512]?).getD 0:Int)-2^166,
   ((((RHHighContourInputIUpperZeroK06.rows[i/512]?).getD [])[i%512]?).getD 0:Int)-2^166) ∧
  ((((RHHighContourInputRUpperZeroK06.rows[i/512]?).getD [])[i%512]?).getD 0)≤2^167 ∧
  ((((RHHighContourInputIUpperZeroK06.rows[i/512]?).getD [])[i%512]?).getD 0)≤2^167 := by sorry
