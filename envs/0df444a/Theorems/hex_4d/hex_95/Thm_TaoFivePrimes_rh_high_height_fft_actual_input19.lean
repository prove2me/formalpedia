-- Prove2me | Theorems.hex_4d.hex_95.Thm_TaoFivePrimes_rh_high_height_fft_actual_input19
-- name    : TaoFivePrimes.rh_high_height_fft_actual_input19
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T11:11:44.134452+00:00
-- url     : https://prove2.me/theorems/4d953611-5ef6-4d87-9d92-4cbe88ec9796
-- title:
--   TaoFivePrimes.rh_high_height_fft_actual_input19
-- statement:
--   All16384 order19 chirped FFT input pairs are exactly the128-bit rational gamma algorithm normalized to80 bits, multiplied by the80-bit indexed chirps. Ordinary sequential16-entry kernel checks are joined to all32 accepted normalized-moment arithmetic packets. This exact arithmetic equality requires separate analytic error and FFT-soundness proofs before a sign or count conclusion.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_5f.hex_02.Def_TaoFivePrimes_RHHighNormalizedMomentArithmetic
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_fa.hex_0b.Def_TaoFivePrimes_RHHighFFTInputR19
import Definitions.hex_18.hex_83.Def_TaoFivePrimes_RHHighFFTInputI19

theorem TaoFivePrimes.rh_high_height_fft_actual_input19 :
  ∀ i : Nat,i<16384 →
  let m:=RHHighMomentArithmetic.moment i (RHHighGammaArithmetic.compute i) 19
  let c:=RHHighFFTArithmeticBase.chirp i
  (m.1*c.1+m.2*c.2,m.2*c.1-m.1*c.2)=
    ((((((RHHighFFTInputR19.rows[i/512]?).getD [])[i%512]?).getD 0:Nat):Int)-2^166,
     (((((RHHighFFTInputI19.rows[i/512]?).getD [])[i%512]?).getD 0:Nat):Int)-2^166) := by sorry
