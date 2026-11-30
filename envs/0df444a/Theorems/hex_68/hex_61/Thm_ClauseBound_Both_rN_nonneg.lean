-- Prove2me | Theorems.hex_68.hex_61.Thm_ClauseBound_Both_rN_nonneg
-- name    : ClauseBound.Both.rN_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T01:37:23.116487+00:00
-- url     : https://prove2.me/theorems/68617cec-f397-4ec0-aea6-21854c4ab245
-- title:
--   Both: r N nonneg
-- statement:
--   log₂ log₂(n+4)/(log₂(n+4))^α ≥ 0.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/MainBoth.lean#L68-L72
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/MainBoth.lean#L68-L72

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_f9.hex_14.Def_FixedWidthVariableBoundStatement
import Definitions.hex_23.hex_f5.Def_ClauseBound_Both_Defs
import Definitions.hex_7c.hex_0d.Def_ClauseBound_Gen_Defs
import Definitions.hex_da.hex_63.Def_ClauseBound_Both_TimeM
import Definitions.hex_1f.hex_69.Def_ClauseBound_Both_End
import Definitions.hex_06.hex_bd.Def_ClauseBoundStatement
import Definitions.hex_cf.hex_6f.Def_ClauseBound_Inst_Half
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_57.hex_06.Def_ClauseBound_TopN_Gen
import Definitions.hex_57.hex_06.Def_ClauseBound_TopN_Gen
import Definitions.hex_ba.hex_00.Def_ClauseBound_ParityChecks_TopOL
import Definitions.hex_9a.hex_03.Def_ClauseBound_ParityChecks_CertTopOL
import Definitions.hex_75.hex_db.Def_ClauseBound_ParityChecks_CertOL
import Definitions.hex_46.hex_fa.Def_ClauseBound_ParityChecks_BudgetOL
import Definitions.hex_f3.hex_4c.Def_ClauseBound_ParityChecks_ArithOL
import Definitions.hex_de.hex_74.Def_ClauseBound_TopN_Budget
import Definitions.hex_9a.hex_3e.Def_ClauseBound_TopN_Walk
import Definitions.hex_e5.hex_9c.Def_ClauseBound_Gen_End
import Definitions.hex_40.hex_4c.Def_ClauseBound_Gen_Chain
import Definitions.hex_58.hex_0c.Def_ClauseBound_Gen_Rate
import Definitions.hex_cf.hex_e2.Def_ClauseBound_Gen_Pick
import Definitions.hex_ac.hex_2d.Def_ClauseBound_Gen_Seq
import Definitions.hex_26.hex_d3.Def_ClauseBound_Inst_HalfEnd
import Definitions.hex_f9.hex_50.Def_ClauseBound_Inst_CertHalf
import Definitions.hex_b4.hex_44.Def_ClauseBound_Alg_Enum
import Definitions.hex_91.hex_61.Def_ClauseBound_Alg_Grid
import Definitions.hex_07.hex_7b.Def_ClauseBound_Alg_Level
import Definitions.hex_60.hex_79.Def_ClauseBound_Alg_Descend
import Definitions.hex_9e.hex_39.Def_ClauseBound_Alg_Need
import Definitions.hex_d2.hex_6a.Def_ClauseBound_Alg_NeedC
import Definitions.hex_bb.hex_df.Def_ClauseBound_Alg_CertEnum
import Definitions.hex_1d.hex_27.Def_ClauseBound_Alg_CertGridG
import Definitions.hex_6c.hex_c5.Def_ClauseBound_Alg_CertLevel
import Definitions.hex_25.hex_0a.Def_ClauseBound_Alg_CertTopNet
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_8c.hex_53.Def_ClauseBound_Alg_TopVal
import Definitions.hex_17.hex_83.Def_ClauseBound_Alg_CertTop
import Definitions.hex_85.hex_b4.Def_ClauseBound_Alg_TopArith
import Definitions.hex_46.hex_c9.Def_PaddedDescent_Col_CertG
import Definitions.hex_d4.hex_50.Def_PaddedDescent_F_CertMark
import Definitions.hex_a3.hex_72.Def_CountKSatRate_Tree
import Definitions.hex_b3.hex_e3.Def_CountKSatRate_Walk
import Definitions.hex_6b.hex_10.Def_CountKSatRate_Pad
import Definitions.hex_7e.hex_c0.Def_CountKSatRate_Brute
import Definitions.hex_a8.hex_ab.Def_CountKSatRate_Stack
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_d2.hex_cd.Def_ClauseBound_MainBoth
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Both
open Groundwork PaddedDescent PaddedDescent.F CountKSat CountKSatRate ClauseBound.Alg ClauseBound.Gen ClauseBound.Gen.End Levels.Gen ClauseBound.TopN ClauseBound.TopN.Arith ClauseBound.TopN.GenN ClauseBound.ParityChecks

theorem ClauseBound.Both.rN_nonneg (α : ℝ) (n : ℕ) : 0 ≤ SatK.rN 1 α n := by sorry
