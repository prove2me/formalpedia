-- Prove2me | Theorems.hex_a9.hex_2b.Thm_TaoFivePrimes_rh_batch01_height_real_input_neg64_slice00
-- name    : TaoFivePrimes.rh_batch01_height_real_input_neg64_slice00
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T17:46:54.505903+00:00
-- url     : https://prove2.me/theorems/a92b6a25-9e6d-4613-bb27-cd4aefa77ffd
-- title:
--   TaoFivePrimes.rh_batch01_height_real_input_neg64_slice00
-- statement:
--   Exact chirped input identities and167-bit magnitude bounds for the512 nonzero sparse real-spectrum positions beginning at0. Ordinary sequential16-entry kernel checks; no analytic, sign, count or RH claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_d9.hex_b5.Def_TaoFivePrimes_RHBatch01ContourInputRRealNeg64
import Definitions.hex_ef.hex_c4.Def_TaoFivePrimes_RHBatch01ContourInputIRealNeg64
import Definitions.hex_3f.hex_50.Def_TaoFivePrimes_RHBatch01RealSpectrumNeg64

theorem TaoFivePrimes.rh_batch01_height_real_input_neg64_slice00 :
 ∀i:Nat,i<512 →
 RHHighContourVector.raw RHBatch01RealSpectrumNeg64.rows.flatten RHHighFFTArithmeticBase.chirp (0+i)=
  ((((((RHBatch01ContourInputRRealNeg64.rows[0]?).getD [])[i]?).getD 0:Nat):Int)-2^166,
   (((((RHBatch01ContourInputIRealNeg64.rows[0]?).getD [])[i]?).getD 0:Nat):Int)-2^166) ∧
  ((((RHBatch01ContourInputRRealNeg64.rows[0]?).getD [])[i]?).getD 0)≤2^167 ∧
  ((((RHBatch01ContourInputIRealNeg64.rows[0]?).getD [])[i]?).getD 0)≤2^167 := by sorry
