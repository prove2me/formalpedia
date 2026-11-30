-- Prove2me | Theorems.hex_97.hex_69.Thm_TaoFivePrimes_rh_high_height_gamma_fft_array_bounds
-- name    : TaoFivePrimes.rh_high_height_gamma_fft_array_bounds
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T06:22:07.496442+00:00
-- url     : https://prove2.me/theorems/9769019e-80dc-45b8-98d1-1dde01e1c169
-- title:
--   TaoFivePrimes.rh_high_height_gamma_fft_array_bounds
-- statement:
--   Exact ordinary-kernel shape and magnitude bounds for all52 proposed gamma-FFT input matrices:16384 entries,512-entry rows, and every biased natural input at most2^167. Linear traversals supply shared hypotheses for generic FFT soundness without changing the separately checked actual-moment input identities. This is no analytic accuracy, sign, count or RH claim.
-- source:
--   Existing Platt Fourier construction and Bluestein convolution, DOI10.1090/mcom/3198. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_40.hex_b0.Def_TaoFivePrimes_RHHighFFTInputR00
import Definitions.hex_8f.hex_a5.Def_TaoFivePrimes_RHHighFFTInputI00
import Definitions.hex_ed.hex_db.Def_TaoFivePrimes_RHHighFFTInputR01
import Definitions.hex_57.hex_35.Def_TaoFivePrimes_RHHighFFTInputI01
import Definitions.hex_47.hex_a0.Def_TaoFivePrimes_RHHighFFTInputR02
import Definitions.hex_e1.hex_77.Def_TaoFivePrimes_RHHighFFTInputI02
import Definitions.hex_92.hex_db.Def_TaoFivePrimes_RHHighFFTInputR03
import Definitions.hex_4f.hex_02.Def_TaoFivePrimes_RHHighFFTInputI03
import Definitions.hex_7f.hex_72.Def_TaoFivePrimes_RHHighFFTInputR04
import Definitions.hex_ef.hex_61.Def_TaoFivePrimes_RHHighFFTInputI04
import Definitions.hex_5f.hex_bc.Def_TaoFivePrimes_RHHighFFTInputR05
import Definitions.hex_1c.hex_f4.Def_TaoFivePrimes_RHHighFFTInputI05
import Definitions.hex_b2.hex_f1.Def_TaoFivePrimes_RHHighFFTInputR06
import Definitions.hex_20.hex_c8.Def_TaoFivePrimes_RHHighFFTInputI06
import Definitions.hex_6f.hex_37.Def_TaoFivePrimes_RHHighFFTInputR07
import Definitions.hex_ab.hex_35.Def_TaoFivePrimes_RHHighFFTInputI07
import Definitions.hex_8d.hex_03.Def_TaoFivePrimes_RHHighFFTInputR08
import Definitions.hex_01.hex_84.Def_TaoFivePrimes_RHHighFFTInputI08
import Definitions.hex_10.hex_66.Def_TaoFivePrimes_RHHighFFTInputR09
import Definitions.hex_a5.hex_c7.Def_TaoFivePrimes_RHHighFFTInputI09
import Definitions.hex_2c.hex_cc.Def_TaoFivePrimes_RHHighFFTInputR10
import Definitions.hex_f4.hex_c8.Def_TaoFivePrimes_RHHighFFTInputI10
import Definitions.hex_64.hex_ba.Def_TaoFivePrimes_RHHighFFTInputR11
import Definitions.hex_2a.hex_3a.Def_TaoFivePrimes_RHHighFFTInputI11
import Definitions.hex_b2.hex_5d.Def_TaoFivePrimes_RHHighFFTInputR12
import Definitions.hex_71.hex_6b.Def_TaoFivePrimes_RHHighFFTInputI12
import Definitions.hex_3c.hex_57.Def_TaoFivePrimes_RHHighFFTInputR13
import Definitions.hex_c8.hex_2f.Def_TaoFivePrimes_RHHighFFTInputI13
import Definitions.hex_18.hex_d3.Def_TaoFivePrimes_RHHighFFTInputR14
import Definitions.hex_b7.hex_66.Def_TaoFivePrimes_RHHighFFTInputI14
import Definitions.hex_c9.hex_87.Def_TaoFivePrimes_RHHighFFTInputR15
import Definitions.hex_c5.hex_94.Def_TaoFivePrimes_RHHighFFTInputI15
import Definitions.hex_9a.hex_17.Def_TaoFivePrimes_RHHighFFTInputR16
import Definitions.hex_05.hex_88.Def_TaoFivePrimes_RHHighFFTInputI16
import Definitions.hex_5d.hex_1f.Def_TaoFivePrimes_RHHighFFTInputR17
import Definitions.hex_a4.hex_2f.Def_TaoFivePrimes_RHHighFFTInputI17
import Definitions.hex_25.hex_66.Def_TaoFivePrimes_RHHighFFTInputR18
import Definitions.hex_27.hex_ba.Def_TaoFivePrimes_RHHighFFTInputI18
import Definitions.hex_fa.hex_0b.Def_TaoFivePrimes_RHHighFFTInputR19
import Definitions.hex_18.hex_83.Def_TaoFivePrimes_RHHighFFTInputI19
import Definitions.hex_d2.hex_c2.Def_TaoFivePrimes_RHHighFFTInputR20
import Definitions.hex_b2.hex_5c.Def_TaoFivePrimes_RHHighFFTInputI20
import Definitions.hex_70.hex_52.Def_TaoFivePrimes_RHHighFFTInputR21
import Definitions.hex_de.hex_82.Def_TaoFivePrimes_RHHighFFTInputI21
import Definitions.hex_76.hex_cb.Def_TaoFivePrimes_RHHighFFTInputR22
import Definitions.hex_8f.hex_dd.Def_TaoFivePrimes_RHHighFFTInputI22
import Definitions.hex_17.hex_bb.Def_TaoFivePrimes_RHHighFFTInputR23
import Definitions.hex_8e.hex_95.Def_TaoFivePrimes_RHHighFFTInputI23
import Definitions.hex_43.hex_ee.Def_TaoFivePrimes_RHHighFFTInputR24
import Definitions.hex_bf.hex_89.Def_TaoFivePrimes_RHHighFFTInputI24
import Definitions.hex_d0.hex_ed.Def_TaoFivePrimes_RHHighFFTInputR25
import Definitions.hex_4f.hex_5d.Def_TaoFivePrimes_RHHighFFTInputI25

theorem TaoFivePrimes.rh_high_height_gamma_fft_array_bounds :
  ∀ rows ∈ [RHHighFFTInputR00.rows,RHHighFFTInputI00.rows,RHHighFFTInputR01.rows,RHHighFFTInputI01.rows,RHHighFFTInputR02.rows,RHHighFFTInputI02.rows,RHHighFFTInputR03.rows,RHHighFFTInputI03.rows,RHHighFFTInputR04.rows,RHHighFFTInputI04.rows,RHHighFFTInputR05.rows,RHHighFFTInputI05.rows,RHHighFFTInputR06.rows,RHHighFFTInputI06.rows,RHHighFFTInputR07.rows,RHHighFFTInputI07.rows,RHHighFFTInputR08.rows,RHHighFFTInputI08.rows,RHHighFFTInputR09.rows,RHHighFFTInputI09.rows,RHHighFFTInputR10.rows,RHHighFFTInputI10.rows,RHHighFFTInputR11.rows,RHHighFFTInputI11.rows,RHHighFFTInputR12.rows,RHHighFFTInputI12.rows,RHHighFFTInputR13.rows,RHHighFFTInputI13.rows,RHHighFFTInputR14.rows,RHHighFFTInputI14.rows,RHHighFFTInputR15.rows,RHHighFFTInputI15.rows,RHHighFFTInputR16.rows,RHHighFFTInputI16.rows,RHHighFFTInputR17.rows,RHHighFFTInputI17.rows,RHHighFFTInputR18.rows,RHHighFFTInputI18.rows,RHHighFFTInputR19.rows,RHHighFFTInputI19.rows,RHHighFFTInputR20.rows,RHHighFFTInputI20.rows,RHHighFFTInputR21.rows,RHHighFFTInputI21.rows,RHHighFFTInputR22.rows,RHHighFFTInputI22.rows,RHHighFFTInputR23.rows,RHHighFFTInputI23.rows,RHHighFFTInputR24.rows,RHHighFFTInputI24.rows,RHHighFFTInputR25.rows,RHHighFFTInputI25.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by sorry
