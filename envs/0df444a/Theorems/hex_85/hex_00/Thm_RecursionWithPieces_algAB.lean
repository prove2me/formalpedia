-- Prove2me | Theorems.hex_85.hex_00.Thm_RecursionWithPieces_algAB
-- name    : RecursionWithPieces.algAB
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:03:27.917613+00:00
-- url     : https://prove2.me/theorems/85000aba-ea28-4092-b18a-ae1b0d0e0531
-- title:
--   Recursion With Pieces: alg AB
-- statement:
--   For thresholds Θ that serve (with the bound Lc) and every solver with a sequence of levels,
--   under the hypotheses of `VariableBound.StEndS`: the merged function `ABDG Θ` and the exponent
--   function `eBD` are an algorithm for the two rates; from
--   `correctBDGAB`, with the exponent of the algorithm for the bound in m bounded through the display in
--   the proof of Theorem A(c) (the bound on the logarithm of the number of operations)
--   (`GeneralPieces.TopDisplay.stTopArith2`).
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionWithPieces/Main.lean#L144-L145
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionWithPieces/Main.lean#L144-L145

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3a.hex_58.Def_UniformInKStatement
import Definitions.hex_52.hex_15.Def_RecursionWithPieces_Defs
import Definitions.hex_c4.hex_e6.Def_UniformInK_Top_Defs
import Definitions.hex_0a.hex_cb.Def_RecursionWithPieces_Master
import Definitions.hex_d0.hex_68.Def_GeneralPieces_Main
import Definitions.hex_27.hex_7f.Def_GeneralPieces_Tied_Bound
import Definitions.hex_17.hex_9f.Def_GeneralPieces_Top_CaseI
import Definitions.hex_78.hex_e3.Def_GeneralPieces_Num_TopDisplay
import Definitions.hex_b4.hex_b3.Def_GeneralPieces_Num_PartAUse
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_9e.hex_39.Def_ClauseBound_Alg_Need
import Definitions.hex_c1.hex_b6.Def_SparsifyThenCount_Main
import Definitions.hex_84.hex_6c.Def_SparsifyThenCount_PlanUsed
import Definitions.hex_4b.hex_22.Def_SparsifyThenCount_Correct
import Definitions.hex_df.hex_7a.Def_SparsifyThenCount_CorrectB
import Definitions.hex_49.hex_64.Def_SparsifyThenCount_Tied
import Definitions.hex_60.hex_fc.Def_VariableBound_MainPrinted
import Definitions.hex_66.hex_13.Def_VariableBound_Printed_Tied
import Definitions.hex_e3.hex_d1.Def_VariableBound_Paper_Decide
import Definitions.hex_dd.hex_d7.Def_VariableBound_StepParity
import Definitions.hex_25.hex_b1.Def_VariableBound_Family_Main
import Definitions.hex_14.hex_0e.Def_VariableBound_Field_Family
import Definitions.hex_72.hex_7e.Def_VariableBound_Params_Spec
import Definitions.hex_30.hex_2f.Def_VariableBound_Params_Ineq
import Definitions.hex_61.hex_eb.Def_VariableBound_Search_Correct
import Definitions.hex_d8.hex_ad.Def_VariableBound_Net_Main
import Definitions.hex_c5.hex_8a.Def_VariableBound_Net_Ev
import Definitions.hex_e2.hex_3d.Def_VariableBound_Count_Correct
import Definitions.hex_1d.hex_3e.Def_VariableBound_Top_Budget
import Definitions.hex_22.hex_5d.Def_VariableBound_Top_ArithPlan
import Definitions.hex_ec.hex_26.Def_StepSparsify_WalkCount
import Definitions.hex_cc.hex_0c.Def_StepSparsify_CalServes
import Definitions.hex_6e.hex_96.Def_UniformInK_Top_Correct
import Definitions.hex_86.hex_05.Def_UniformInK_Top_CorrectB
import Definitions.hex_c1.hex_0f.Def_UniformInK_Top_Leaves
import Definitions.hex_d2.hex_cd.Def_ClauseBound_MainBoth
import Definitions.hex_da.hex_63.Def_ClauseBound_Both_TimeM
import Definitions.hex_8c.hex_53.Def_ClauseBound_Alg_TopVal
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_6b.hex_10.Def_CountKSatRate_Pad
import Definitions.hex_7e.hex_c0.Def_CountKSatRate_Brute
import Definitions.hex_44.hex_f6.Def_RecursionWithPieces_Main
set_option autoImplicit false
section
section
open RecursionWithPieces
open Groundwork PaddedDescent PaddedDescent.F CountKSat CountKSatRate ClauseBound.Alg ClauseBound.Both ClauseBound.ParityChecks ClauseBound.TopN UniformInK VariableBound VariableBound.Decide SparsifyThenCount GeneralPieces

theorem RecursionWithPieces.algAB (Θ : ℕ → ℕ → ℕ → ℕ) (Lc : ℕ → ℕ → ℕ) (hΘ : StepSparsify.Serves Θ Lc) : StAlgSG Θ := by sorry
