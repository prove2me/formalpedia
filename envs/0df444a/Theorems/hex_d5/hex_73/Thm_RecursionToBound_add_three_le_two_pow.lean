-- Prove2me | Theorems.hex_d5.hex_73.Thm_RecursionToBound_add_three_le_two_pow
-- name    : RecursionToBound.add_three_le_two_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:56:18.796311+00:00
-- url     : https://prove2.me/theorems/d5735675-b8d5-4c0b-a9aa-4edff4f9fe4d
-- title:
--   Recursion To Bound: add three le two pow
-- statement:
--   β + 3 ≤ 2^β for β ≥ 3.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/OneOutput.lean#L237-L242
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/OneOutput.lean#L237-L242

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_12.hex_be.Def_RecursionToBound_Defs
import Definitions.hex_50.hex_a3.Def_VariableBound_Top_ArithDefs
import Definitions.hex_02.hex_bd.Def_RecursionToBound_Numbers
import Definitions.hex_63.hex_44.Def_VariableBound_Top_ArithNat
import Definitions.hex_ea.hex_0a.Def_UniformInK_Top_ArithMaster
import Definitions.hex_d8.hex_ad.Def_VariableBound_Net_Main
import Definitions.hex_1d.hex_de.Def_VariableBound_Net_StepCost
import Definitions.hex_d2.hex_dc.Def_VariableBound_Printed_VariablesA_Level
import Definitions.hex_13.hex_0b.Def_VariableBound_Printed_VariablesA_Arith
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_85.hex_b4.Def_ClauseBound_Alg_TopArith
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Definitions.hex_43.hex_e9.Def_RecursionToBound_OneOutput
set_option autoImplicit false
section
section
open RecursionToBound
open Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.TopArith ClauseBound.ParityChecks UniformInK VariableBound.Net MainTheoremForms VariableBound.Paper

theorem RecursionToBound.add_three_le_two_pow {β : ℕ} (h : 3 ≤ β) : β + 3 ≤ 2 ^ β := by sorry
