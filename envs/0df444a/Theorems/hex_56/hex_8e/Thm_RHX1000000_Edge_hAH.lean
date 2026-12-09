-- Prove2me | Theorems.hex_56.hex_8e.Thm_RHX1000000_Edge_hAH
-- name    : RHX1000000.Edge.hAH
-- status  : Open
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T08:13:02.443986+00:00
-- url     : https://prove2.me/theorems/568e86bd-17ad-4152-9f0c-fdaf8c5f4f1e
-- title:
--   Horizontal argument change of ζ at height 1000000
-- statement:
--   The horizontal argument change of $\zeta$ along $\sigma\in[2,-1]$ at height $t=10^6$ lies in the certified enclosure of the edge data:
--
--   $$
--   \Delta_{\sigma=2\to-1}\arg\zeta(\sigma+10^6\,i)\in[Lo,\,Hi].
--   $$
-- source:
--   Computational certificate extending the kernel-checked verification of the Riemann hypothesis on prove2.me (published ArdaRH65K framework, Proved to height 65000; extended to height 100000 by the RHX100000 problems) to height 1000000; data produced by an exact integer Rust port of the framework checkers and checked by the Lean kernel.

import Definitions.hex_6e.hex_a7.Def_ArdaRH65K_Probes_ArbEconomics_Sound
import Definitions.hex_1e.hex_d9.Def_ArdaRH65K_ThetaValue
import Definitions.hex_59.hex_e4.Def_ArdaRH65K_Turing121_Arb4_Edge
import Definitions.hex_62.hex_91.Def_ArdaRH65K_Turing121_Arb4_Q
import Definitions.hex_c0.hex_59.Def_ArdaRH65K_Turing121_Arb4_Side
import Definitions.hex_a6.hex_98.Def_ArdaRH65K_Turing121_Arb4_Slab
import Definitions.hex_45.hex_81.Def_ArdaRH65K_Turing121_ArctanTaylor
import Definitions.hex_43.hex_d5.Def_ArdaRH65K_Turing121_ArgHoriz
import Definitions.hex_6b.hex_7b.Def_ArdaRH65K_Turing121_DiffractionCore
import Definitions.hex_13.hex_8e.Def_ArdaRH65K_Turing121_DlvpTheta
import Definitions.hex_0b.hex_d7.Def_ArdaRH65K_Turing121_DlvpZetaRateEffective
import Definitions.hex_59.hex_c4.Def_ArdaRH65K_Turing121_EMZeta
import Definitions.hex_05.hex_15.Def_ArdaRH65K_Turing121_EMZetaComplex
import Definitions.hex_bf.hex_7f.Def_ArdaRH65K_Turing121_EMZetaHigh
import Definitions.hex_a7.hex_2c.Def_ArdaRH65K_Turing121_EMZetaHighCheck
import Definitions.hex_30.hex_c6.Def_ArdaRH65K_Turing121_EMZetaOfflineCheck
import Definitions.hex_48.hex_41.Def_ArdaRH65K_Turing121_EMZetaOfflineCore
import Definitions.hex_3e.hex_28.Def_ArdaRH65K_Turing121_EMZetaOfflineEval
import Definitions.hex_d7.hex_f2.Def_ArdaRH65K_Turing121_EMZetaOfflineSlab
import Definitions.hex_20.hex_cf.Def_ArdaRH65K_Turing121_EMZetaOfflineSlabCheck
import Definitions.hex_dc.hex_2b.Def_ArdaRH65K_Turing121_EMZetaOfflineSlabClear
import Definitions.hex_7a.hex_58.Def_ArdaRH65K_Turing121_EMZetaOfflineSound
import Definitions.hex_b8.hex_ef.Def_ArdaRH65K_Turing121_EMZetaTail
import Definitions.hex_61.hex_33.Def_ArdaRH65K_Turing121_EdgeClearGlue
import Definitions.hex_dd.hex_36.Def_ArdaRH65K_Turing121_H1000Octant
import Definitions.hex_66.hex_77.Def_ArdaRH65K_Turing121_H11K_EdgeSplit
import Definitions.hex_bf.hex_16.Def_ArdaRH65K_Turing121_Probes_ArbEconomics_Zeta
import Definitions.hex_e7.hex_43.Def_ArdaRH65K_Turing121_RHInBoxAnalytic
import Definitions.hex_b4.hex_31.Def_ArdaRH65K_Turing121_StripRepr
import Definitions.hex_17.hex_2a.Def_ArdaRH65K_Turing121_StripReprR1
import Definitions.hex_04.hex_96.Def_ArdaRH65K_Turing121_TuringBand
import Definitions.hex_1d.hex_6f.Def_ArdaRH65K_XiLineZeros
import Definitions.hex_fc.hex_6c.Def_ArdaRS_Arithmetic
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Definitions.hex_40.hex_4e.Def_RHX1E6_RunE00
import Definitions.hex_91.hex_d7.Def_RHX1E6_RunE01
import Definitions.hex_b3.hex_8e.Def_RHX1E6_RunE02
import Definitions.hex_55.hex_d5.Def_RHX1E6_RunE03
import Definitions.hex_0e.hex_44.Def_RHX1E6_RunE04
import Definitions.hex_0e.hex_8b.Def_RHX1E6_RunE05
import Definitions.hex_1b.hex_92.Def_RHX1E6_RunE06
import Definitions.hex_b0.hex_a3.Def_RHX1E6_RunE07
import Definitions.hex_f7.hex_c5.Def_RHX1E6_RunE08
import Definitions.hex_38.hex_af.Def_RHX1E6_RunE09
import Definitions.hex_34.hex_01.Def_RHX1E6_RunE10
import Definitions.hex_73.hex_8d.Def_RHX1E6_RunE11
import Definitions.hex_32.hex_50.Def_RHX1E6_RunE12
import Definitions.hex_99.hex_32.Def_RHX1E6_RunE13
import Definitions.hex_a9.hex_ca.Def_RHX1E6_RunE14
import Definitions.hex_b9.hex_4f.Def_RHX1E6_RunE15
import Definitions.hex_7b.hex_38.Def_RHX1E6_RunE16
import Definitions.hex_93.hex_64.Def_RHX1E6_RunE17
import Definitions.hex_85.hex_91.Def_RHX1E6_RunE18
import Definitions.hex_a9.hex_cb.Def_RHX1E6_RunE19
import Definitions.hex_4f.hex_75.Def_RHX1E6_RunE20
import Definitions.hex_1a.hex_2a.Def_RHX1E6_RunE21
import Definitions.hex_46.hex_40.Def_RHX1E6_RunE22
import Definitions.hex_0e.hex_57.Def_RHX1E6_RunE23
import Definitions.hex_49.hex_6b.Def_RHX1E6_RunE24
import Definitions.hex_3b.hex_ae.Def_RHX1E6_RunE25
import Definitions.hex_0d.hex_41.Def_RHX1E6_RunE26
import Definitions.hex_7c.hex_7e.Def_RHX1E6_RunE27
import Definitions.hex_f3.hex_31.Def_RHX1E6_RunE28
import Definitions.hex_7b.hex_0b.Def_RHX1E6_RunE29
import Definitions.hex_19.hex_05.Def_RHX1E6_RunE30
import Definitions.hex_22.hex_1d.Def_RHX1E6_RunE31
import Definitions.hex_0d.hex_91.Def_RHX1E6_RunE32
import Definitions.hex_78.hex_5c.Def_RHX1E6_RunE33
import Definitions.hex_5f.hex_18.Def_RHX1E6_RunE34
import Definitions.hex_bd.hex_55.Def_RHX1E6_RunE35
import Definitions.hex_7f.hex_70.Def_RHX1E6_RunE36
import Definitions.hex_10.hex_38.Def_RHX1E6_RunE37
import Definitions.hex_11.hex_3d.Def_RHX1E6_RunE38
import Definitions.hex_82.hex_24.Def_RHX1E6_RunE39
import Definitions.hex_4c.hex_54.Def_RHX1E6_RunE40
import Definitions.hex_6d.hex_ad.Def_RHX1E6_RunE41
import Definitions.hex_5a.hex_ad.Def_RHX1E6_RunE42
import Definitions.hex_82.hex_37.Def_RHX1E6_RunE43
import Definitions.hex_73.hex_2f.Def_RHX1E6_RunE44
import Definitions.hex_65.hex_81.Def_RHX1E6_RunE45
import Definitions.hex_5a.hex_bd.Def_RHX1E6_RunE46
import Definitions.hex_fe.hex_ee.Def_RHX1E6_RunE47
import Definitions.hex_63.hex_5b.Def_RHX1E6_RunE48
import Definitions.hex_20.hex_bb.Def_RHX1E6_RunE49
import Definitions.hex_73.hex_12.Def_RHX1E6_RunE50
import Definitions.hex_08.hex_e6.Def_RHX1E6_RunE51
import Definitions.hex_d8.hex_4a.Def_RHX1E6_RunE52
import Definitions.hex_12.hex_ae.Def_RHX1E6_RunE53
import Definitions.hex_df.hex_31.Def_RHX1E6_RunE54
import Definitions.hex_3f.hex_47.Def_RHX1E6_RunE55
import Definitions.hex_87.hex_ec.Def_RHX1E6_RunE56
import Definitions.hex_fa.hex_c4.Def_RHX1E6_RunE57
import Definitions.hex_96.hex_e9.Def_RHX1E6_RunE58
import Definitions.hex_8d.hex_7a.Def_RHX1E6_RunE59
import Definitions.hex_42.hex_77.Def_RHX1E6_RunE60
import Definitions.hex_98.hex_10.Def_RHX1E6_RunE61
import Definitions.hex_88.hex_52.Def_RHX1E6_RunE62
import Definitions.hex_54.hex_05.Def_RHX1E6_RunE63
import Definitions.hex_9a.hex_dd.Def_RHX1E6_RunE64
import Definitions.hex_a1.hex_7a.Def_RHX1E6_RunE65
import Definitions.hex_38.hex_13.Def_RHX1E6_RunE66
import Definitions.hex_6c.hex_72.Def_RHX1E6_RunE67
import Definitions.hex_50.hex_d2.Def_RHX1E6_RunE68
import Definitions.hex_42.hex_21.Def_RHX1E6_RunE69
import Definitions.hex_71.hex_60.Def_RHX1E6_RunE70
import Definitions.hex_db.hex_51.Def_RHX1E6_RunE71
import Definitions.hex_72.hex_47.Def_RHX1E6_RunE72
import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_73.hex_cf.Def_RHX_RunChain
import Definitions.hex_2c.hex_0f.Def_RHX_RunSplit
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Arb4 Arb4.Q

theorem RHX1000000.Edge.hAH :
    DiffractionCore.argChangeHoriz riemannZeta (1000000 : ℝ) 2 (-1) ∈
      Set.Icc RHX1000000.Edge.E.Lo.val RHX1000000.Edge.E.Hi.val := by
  sorry
