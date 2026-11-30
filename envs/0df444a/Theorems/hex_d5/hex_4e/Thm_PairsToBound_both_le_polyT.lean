-- Prove2me | Theorems.hex_d5.hex_4e.Thm_PairsToBound_both_le_polyT
-- name    : PairsToBound.both_le_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:56:29.721423+00:00
-- url     : https://prove2.me/theorems/d54eeeff-fa7e-4206-85c7-4b2dee8606f5
-- title:
--   Pairs To Bound: both le poly T
-- statement:
--   Comparing two polynomial-time numbers with a third is polynomial-time.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/PairsToBound/FrontEnd.lean#L140-L141
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/PairsToBound/FrontEnd.lean#L140-L141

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
set_option autoImplicit false
section
section
open PairsToBound
open Groundwork Groundwork.Prog PaddedDescent.F ClauseBound.Alg MainTheoremForms VariableBound.Rename
open Sat3 (CNF)
variable {α : Type} [Enc α]

theorem PairsToBound.both_le_polyT {a b c : α → ℕ} (ha : PolyT a) (hb : PolyT b) (hc : PolyT c) : PolyT fun x => decide (a x ≤ c x) && decide (b x ≤ c x) := by sorry
