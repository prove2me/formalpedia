-- Prove2me | Theorems.hex_a3.hex_52.Thm_MainTheoremForms_thmVariablesAInParticular
-- name    : MainTheoremForms.thmVariablesAInParticular
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T04:41:28.919202+00:00
-- url     : https://prove2.me/theorems/a3525d87-6933-439b-83be-051f172b115e
-- title:
--   Main Theorem Forms: thm Variables AIn Particular
-- statement:
--   Theorem D (a), last sentence: if e_ℓ ≤ c·(log K_ℓ)^(−α′) for all ℓ, with α′ > 0, a machine with
--   the bound of Theorem D (a) takes at most 2^{C'·k²·n·log log n/(log n)^α′} steps, for n ≥ K₀^17 and 3
--   ≤ k ≤ (log n)^(1/4).
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Printed/ThmVariablesA.lean#L54-L54
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Printed/ThmVariablesA.lean#L54-L54

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_22.hex_01.Def_VariableBound_Printed_ThmVariablesADefs
import Definitions.hex_d2.hex_dc.Def_VariableBound_Printed_VariablesA_Level
import Definitions.hex_79.hex_3f.Def_VariableBound_Printed_VariablesA_StepSparsify
import Definitions.hex_2c.hex_07.Def_VariableBound_Printed_VariablesA_Setting
import Definitions.hex_67.hex_6c.Def_VariableBound_Printed_VariablesA_Main
import Definitions.hex_30.hex_2f.Def_VariableBound_Params_Ineq
import Definitions.hex_6e.hex_96.Def_UniformInK_Top_Correct
import Definitions.hex_c4.hex_e6.Def_UniformInK_Top_Defs
import Definitions.hex_27.hex_20.Def_ClauseBound_ParityChecks_CertPar
import Definitions.hex_eb.hex_82.Def_ClauseBound_TopN_Cert
import Definitions.hex_75.hex_db.Def_ClauseBound_ParityChecks_CertOL
import Definitions.hex_4b.hex_5b.Def_UniformInK_Cert_Top
import Definitions.hex_50.hex_3e.Def_UniformInK_Tree_Tree
import Definitions.hex_bf.hex_9a.Def_UniformInK_Tree_Defs
import Definitions.hex_61.hex_1f.Def_UniformInK_Tree_Stack
import Definitions.hex_10.hex_b5.Def_UniformInK_Spars_Main
import Definitions.hex_36.hex_9f.Def_UniformInK_Cert_Walk
import Definitions.hex_c1.hex_0f.Def_UniformInK_Top_Leaves
import Definitions.hex_3f.hex_52.Def_UniformInK_Top_Budget
import Definitions.hex_cb.hex_1d.Def_UniformInK_Top_ArithDefs
import Definitions.hex_f9.hex_14.Def_FixedWidthVariableBoundStatement
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_25.hex_0a.Def_ClauseBound_Alg_CertTopNet
import Definitions.hex_46.hex_c9.Def_PaddedDescent_Col_CertG
import Definitions.hex_d4.hex_50.Def_PaddedDescent_F_CertMark
import Definitions.hex_b3.hex_e3.Def_CountKSatRate_Walk
import Definitions.hex_6b.hex_10.Def_CountKSatRate_Pad
import Definitions.hex_7e.hex_c0.Def_CountKSatRate_Brute
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_b8.hex_ce.Def_VariableBound_Printed_ThmVariablesA
import Theorems.hex_bf.hex_72.Thm_VariableBound_VariablesA_thmVariablesAInParticular

set_option autoImplicit false
section
section
open MainTheoremForms
open Groundwork PaddedDescent PaddedDescent.F CountKSat CountKSatRate ClauseBound.Alg ClauseBound.ParityChecks UniformInK VariableBound.VariablesA

theorem MainTheoremForms.thmVariablesAInParticular : ThmVariablesAInParticular := by sorry
