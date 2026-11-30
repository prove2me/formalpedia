-- Prove2me | Theorems.hex_5c.hex_f8.Thm_ThmVariables_e_pos
-- name    : ThmVariables.e_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T01:36:33.134764+00:00
-- url     : https://prove2.me/theorems/5cf80550-b0e9-41bc-8645-29bfd854013c
-- title:
--   Thm Variables: e pos
-- statement:
--   For K, e, C₀ with the printed inequalities (`CliqueLevels.Levels`): e_ℓ > 0.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/ThmVariables/Bound.lean#L57-L59
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/ThmVariables/Bound.lean#L57-L59

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_5c.hex_d5.Def_ThmVariables_Defs
import Definitions.hex_02.hex_bd.Def_RecursionToBound_Numbers
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_13.hex_0b.Def_VariableBound_Printed_VariablesA_Arith
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_29.hex_99.Def_ThmVariables_Bound
import Theorems.hex_0c.hex_35.Thm_VariableBound_VariablesA_e_pos

set_option autoImplicit false
section
section
open ThmVariables
open Turing CliqueLevels MainTheoremForms VariableBound.Paper
open Sat3 (CNF)
variable {K : ℕ → ℕ} {e : ℕ → ℝ} {C₀ : ℕ}

theorem ThmVariables.e_pos (hL : Levels K e C₀) (l : ℕ) : 0 < e l := by sorry
