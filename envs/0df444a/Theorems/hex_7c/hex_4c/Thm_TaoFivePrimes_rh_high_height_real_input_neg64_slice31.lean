-- Prove2me | Theorems.hex_7c.hex_4c.Thm_TaoFivePrimes_rh_high_height_real_input_neg64_slice31
-- name    : TaoFivePrimes.rh_high_height_real_input_neg64_slice31
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T08:54:32.394485+00:00
-- url     : https://prove2.me/theorems/7c4c270b-5b33-42c9-b7e1-9e87512b5a95
-- title:
--   TaoFivePrimes.rh_high_height_real_input_neg64_slice31
-- statement:
--   Exact chirped input identities and167-bit magnitude bounds for the512 nonzero sparse real-spectrum positions beginning at15872. Ordinary sequential16-entry kernel checks; no analytic, sign, count or RH claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_58.hex_e4.Def_TaoFivePrimes_RHHighContourInputRRealNeg64
import Definitions.hex_d0.hex_0a.Def_TaoFivePrimes_RHHighContourInputIRealNeg64
import Definitions.hex_97.hex_bf.Def_TaoFivePrimes_RHHighRealSpectrumNeg64

theorem TaoFivePrimes.rh_high_height_real_input_neg64_slice31 :
 ∀i:Nat,i<512 →
 RHHighContourVector.raw RHHighRealSpectrumNeg64.rows.flatten RHHighFFTArithmeticBase.chirp (15872+i)=
  ((((((RHHighContourInputRRealNeg64.rows[31]?).getD [])[i]?).getD 0:Nat):Int)-2^166,
   (((((RHHighContourInputIRealNeg64.rows[31]?).getD [])[i]?).getD 0:Nat):Int)-2^166) ∧
  ((((RHHighContourInputRRealNeg64.rows[31]?).getD [])[i]?).getD 0)≤2^167 ∧
  ((((RHHighContourInputIRealNeg64.rows[31]?).getD [])[i]?).getD 0)≤2^167 := by sorry
