-- Prove2me | Theorems.hex_cb.hex_20.Thm_GeneralPieces_thmRunningTime_d
-- name    : GeneralPieces.thmRunningTime_d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T07:31:58.783631+00:00
-- url     : https://prove2.me/theorems/cb20054c-2d86-4d1c-a559-e995644b8592
-- title:
--   General Pieces: thm Running Time d
-- statement:
--   Part (d). It is derived in `PartD.thmRunningTime_d` from a bound on 3-SAT with the exponent
--   3/19, which the paper does not state and which is proved with a lemma on groupings other than Lemma
--   8; parts (a) to (c) do not use that bound.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/ThmRunningTime.lean#L218-L219
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/ThmRunningTime.lean#L218-L219

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_43.hex_74.Def_AppRunningTimeStatement
import Definitions.hex_19.hex_24.Def_GeneralPieces_Group_Lemma
import Definitions.hex_b9.hex_ca.Def_GeneralPieces_Rec_PartB
import Definitions.hex_a2.hex_d0.Def_GeneralPieces_Rec_Seq
import Definitions.hex_1c.hex_9d.Def_GeneralPieces_Num_PartA
import Definitions.hex_b4.hex_b3.Def_GeneralPieces_Num_PartAUse
import Definitions.hex_fc.hex_1b.Def_GeneralPieces_Num_PartD
import Definitions.hex_78.hex_e3.Def_GeneralPieces_Num_TopDisplay
import Definitions.hex_34.hex_aa.Def_GeneralPieces_DefGenPieces_MayAssume
import Definitions.hex_e5.hex_9c.Def_ClauseBound_Gen_End
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_17.hex_9f.Def_GeneralPieces_Top_CaseI
import Definitions.hex_50.hex_87.Def_GeneralPieces_Top_EndM
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_57.hex_06.Def_ClauseBound_TopN_Gen
import Definitions.hex_57.hex_06.Def_ClauseBound_TopN_Gen
import Definitions.hex_d2.hex_6a.Def_ClauseBound_Alg_NeedC
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_8c.hex_53.Def_ClauseBound_Alg_TopVal
import Definitions.hex_17.hex_83.Def_ClauseBound_Alg_CertTop
import Definitions.hex_4c.hex_23.Def_ClauseBound_Alg_End
import Definitions.hex_b8.hex_02.Def_ClauseBound_ParityChecks_EndOL
import Definitions.hex_ba.hex_00.Def_ClauseBound_ParityChecks_TopOL
import Definitions.hex_9a.hex_03.Def_ClauseBound_ParityChecks_CertTopOL
import Definitions.hex_75.hex_db.Def_ClauseBound_ParityChecks_CertOL
import Definitions.hex_46.hex_fa.Def_ClauseBound_ParityChecks_BudgetOL
import Definitions.hex_f3.hex_4c.Def_ClauseBound_ParityChecks_ArithOL
import Definitions.hex_7c.hex_98.Def_ClauseBound_ParityChecks_Ev
import Definitions.hex_34.hex_0f.Def_ClauseBound_ParityChecks_Count
import Definitions.hex_15.hex_08.Def_ClauseBound_ParityChecks_Shape
import Definitions.hex_49.hex_32.Def_ClauseBound_ParityChecks_Bridge
import Definitions.hex_32.hex_5e.Def_ClauseBound_ParityChecks_ChoiceByPotential
import Definitions.hex_de.hex_74.Def_ClauseBound_TopN_Budget
import Definitions.hex_9a.hex_3e.Def_ClauseBound_TopN_Walk
import Definitions.hex_25.hex_0a.Def_ClauseBound_Alg_CertTopNet
import Definitions.hex_76.hex_fb.Def_PaddedDescent_F_MarkCode
import Definitions.hex_46.hex_0a.Def_PaddedDescent_F_MarkVal
import Definitions.hex_50.hex_61.Def_PaddedDescent_F_MarkProf
import Definitions.hex_0b.hex_18.Def_PaddedDescent_F_MarkSize
import Definitions.hex_d4.hex_50.Def_PaddedDescent_F_CertMark
import Definitions.hex_a3.hex_72.Def_CountKSatRate_Tree
import Definitions.hex_b3.hex_e3.Def_CountKSatRate_Walk
import Definitions.hex_6b.hex_10.Def_CountKSatRate_Pad
import Definitions.hex_7e.hex_c0.Def_CountKSatRate_Brute
import Definitions.hex_a8.hex_ab.Def_CountKSatRate_Stack
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Theorems.hex_0f.hex_28.Thm_GeneralPieces_PartD_thmRunningTime_d
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
section
open GeneralPieces
open Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.Gen ClauseBound.Gen.End Levels.Gen

theorem GeneralPieces.thmRunningTime_d (ρ : ℝ) (c : ℕ) (hE : AppRunningTime.Exist ρ c) : Sat3.InRateTM (AppRunningTime.alpha' ρ / 10) := by sorry
