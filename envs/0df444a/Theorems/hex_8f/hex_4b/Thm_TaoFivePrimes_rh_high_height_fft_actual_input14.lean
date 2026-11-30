-- Prove2me | Theorems.hex_8f.hex_4b.Thm_TaoFivePrimes_rh_high_height_fft_actual_input14
-- name    : TaoFivePrimes.rh_high_height_fft_actual_input14
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T09:33:19.944315+00:00
-- url     : https://prove2.me/theorems/8f4b2f6c-5285-43ea-b34c-282e42e0453c
-- title:
--   TaoFivePrimes.rh_high_height_fft_actual_input14
-- statement:
--   All16384 order14 chirped FFT input pairs are exactly the128-bit rational gamma algorithm normalized to80 bits, multiplied by the80-bit indexed chirps. Ordinary sequential16-entry kernel checks are joined to all32 accepted normalized-moment arithmetic packets. This exact arithmetic equality requires separate analytic error and FFT-soundness proofs before a sign or count conclusion.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_5f.hex_02.Def_TaoFivePrimes_RHHighNormalizedMomentArithmetic
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_18.hex_d3.Def_TaoFivePrimes_RHHighFFTInputR14
import Definitions.hex_b7.hex_66.Def_TaoFivePrimes_RHHighFFTInputI14

theorem TaoFivePrimes.rh_high_height_fft_actual_input14 :
  ∀ i : Nat,i<16384 →
  let m:=RHHighMomentArithmetic.moment i (RHHighGammaArithmetic.compute i) 14
  let c:=RHHighFFTArithmeticBase.chirp i
  (m.1*c.1+m.2*c.2,m.2*c.1-m.1*c.2)=
    ((((((RHHighFFTInputR14.rows[i/512]?).getD [])[i%512]?).getD 0:Nat):Int)-2^166,
     (((((RHHighFFTInputI14.rows[i/512]?).getD [])[i%512]?).getD 0:Nat):Int)-2^166) := by sorry
