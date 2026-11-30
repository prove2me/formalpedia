-- Prove2me | Theorems.hex_bb.hex_bb.Thm_RecursionToBound_clog_facts
-- name    : RecursionToBound.clog_facts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:57:11.138194+00:00
-- url     : https://prove2.me/theorems/bbbbb1da-ccd3-44f1-b824-f50ca32e67a8
-- title:
--   Recursion To Bound: clog facts
-- statement:
--   2^⌈log₂ Δ⌉ ≤ 2Δ, 1 ≤ ⌈log₂ Δ⌉ and ⌈log₂ Δ⌉ + 1 ≤ 3·log Δ, for Δ ≥ 2.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/OneOutput.lean#L259-L273
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/OneOutput.lean#L259-L273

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

theorem RecursionToBound.clog_facts {Δ : ℕ} (hΔ : 2 ≤ Δ) : 2 ^ Nat.clog 2 Δ ≤ 2 * Δ ∧ 1 ≤ Nat.clog 2 Δ ∧ ((Nat.clog 2 Δ + 1 : ℕ) : ℝ) ≤ 3 * lg Δ := by sorry
