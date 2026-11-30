-- Prove2me | Theorems.hex_a7.hex_2b.Thm_RecursionWithPieces_tiedAllCal
-- name    : RecursionWithPieces.tiedAllCal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:07:38.622003+00:00
-- url     : https://prove2.me/theorems/a72bfdc6-7516-4fdb-9b5e-2be2f7d9df69
-- title:
--   Recursion With Pieces: tied All Cal
-- statement:
--   **The end theorem, tied to its function.** There are a constant c and programs (P₀, val) for the
--   pieces of Appendix B such that: the recursion of Appendix A on them, on the schedule of display (40)
--   with the least x₀ of the theorem on the
--   general recursion, satisfies parts (b) and (c), first sentence, of that theorem; the function
--   `fnAll StepSparsify.thCal`, which sparsifies with the thresholds `StepSparsify.thCal`
--   (proof/variables/RecursionWithPieces/Defs.lean says what they are), counts each output by Steps 1 to
--   4 of Appendix D (`VariableBound.countD`) on that recursion,
--   with the level chosen by the named program `pickAB`, and is merged with the algorithm for the bound
--   in m on the same recursion, is with the exponent function `expAll` an algorithm for the rates of
--   Theorem 1; one machine puts out its value
--   on every input, with the pad of 2^(expAll x) units, and counts within the three bounds; a second
--   machine does the same for «some bit is 1»; and for every width and all large n the plan is used. The
--   statement fixes what the machines put out
--   and a bound on their steps, not the steps themselves; it names the algorithm and does not force the
--   argument by which the groupings exist, nor the way in which a network at the top level is handed to
--   the solver. The constant c and the programs are existentially quantified. What differs from the
--   printed text is listed in
--   proof/variables/RecursionWithPieces/Defs.lean.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionWithPieces/Main.lean#L190-L190
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionWithPieces/Main.lean#L190-L190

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

theorem RecursionWithPieces.tiedAllCal : TiedAllCal := by sorry
