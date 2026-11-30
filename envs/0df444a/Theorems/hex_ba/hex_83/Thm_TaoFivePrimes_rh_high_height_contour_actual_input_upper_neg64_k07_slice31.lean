-- Prove2me | Theorems.hex_ba.hex_83.Thm_TaoFivePrimes_rh_high_height_contour_actual_input_upper_neg64_k07_slice31
-- name    : TaoFivePrimes.rh_high_height_contour_actual_input_upper_neg64_k07_slice31
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T09:39:14.992514+00:00
-- url     : https://prove2.me/theorems/ba837305-0d8b-4fc7-a53a-9d2ba66f9aff
-- title:
--   TaoFivePrimes.rh_high_height_contour_actual_input_upper_neg64_k07_slice31
-- statement:
--   Exact chirped input identities and167-bit magnitude bounds for the512 nonzero sparse real-spectrum positions beginning at15872. Ordinary sequential16-entry kernel checks; no analytic, sign, count or RH claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_02.hex_27.Def_TaoFivePrimes_RHHighContourInputRUpperNeg64K07
import Definitions.hex_70.hex_74.Def_TaoFivePrimes_RHHighContourInputIUpperNeg64K07
import Definitions.hex_fe.hex_8a.Def_TaoFivePrimes_RHHighContourSpectrumUpperNeg64K07

theorem TaoFivePrimes.rh_high_height_contour_actual_input_upper_neg64_k07_slice31 :
 ∀i:Nat,i<512 →
 RHHighContourVector.raw RHHighContourSpectrumUpperNeg64K07.rows.flatten RHHighFFTArithmeticBase.chirp (15872+i)=
  ((((((RHHighContourInputRUpperNeg64K07.rows[31]?).getD [])[i]?).getD 0:Nat):Int)-2^166,
   (((((RHHighContourInputIUpperNeg64K07.rows[31]?).getD [])[i]?).getD 0:Nat):Int)-2^166) ∧
  ((((RHHighContourInputRUpperNeg64K07.rows[31]?).getD [])[i]?).getD 0)≤2^167 ∧
  ((((RHHighContourInputIUpperNeg64K07.rows[31]?).getD [])[i]?).getD 0)≤2^167 := by sorry
