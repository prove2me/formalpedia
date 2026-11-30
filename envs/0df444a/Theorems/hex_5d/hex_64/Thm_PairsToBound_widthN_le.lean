-- Prove2me | Theorems.hex_5d.hex_64.Thm_PairsToBound_widthN_le
-- name    : PairsToBound.widthN_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:55:21.19226+00:00
-- url     : https://prove2.me/theorems/5d64f7ad-25ec-46ed-82fe-2c778d748342
-- title:
--   Pairs To Bound: width N le
-- statement:
--   The width is at most 3 plus the number of all literals written in the formula.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/PairsToBound/FrontEnd.lean#L120-L125
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/PairsToBound/FrontEnd.lean#L120-L125

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_8a.hex_06.Def_PairsToBound_Width
import Definitions.hex_51.hex_e3.Def_VariableBound_Paper_Rename_Defs
import Definitions.hex_9a.hex_52.Def_VariableBound_Paper_Rename_Code
import Definitions.hex_fc.hex_7f.Def_VariableBound_Paper_Rename_Cert
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
import Definitions.hex_09.hex_bd.Def_ToTuring_Closure_Basic
import Definitions.hex_15.hex_f7.Def_ToTuring_Lib_Bool
import Definitions.hex_2b.hex_3b.Def_ToTuring_Lib_List1b
import Definitions.hex_ef.hex_a9.Def_ToTuring_Lib_Unary
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_e3.hex_16.Def_PairsToBound_FrontEnd
import Theorems.hex_62.hex_e5.Thm_Groundwork_PolyT_flatMap
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.flatMap
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open PairsToBound
open Groundwork Groundwork.Prog PaddedDescent.F ClauseBound.Alg MainTheoremForms VariableBound.Rename
open Sat3 (CNF)
variable {α : Type} [Enc α]

theorem PairsToBound.widthN_le (ψ : Fml) : widthN ψ ≤ (ψ.flatMap fun C => C).length + 3 := by sorry
