-- Prove2me | Theorems.hex_62.hex_f4.Thm_QueryMachines_Bridge_Proof_size_le_log
-- name    : QueryMachines.Bridge.Proof.size_le_log
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:58:39.090194+00:00
-- url     : https://prove2.me/theorems/62f41581-c032-4f97-9d7c-dfb955a359eb
-- title:
--   Proof: size le log
-- statement:
--   A number m ≥ 1 has at most log m + 1 bits.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedToPadded/Need.lean#L90-L98
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedToPadded/Need.lean#L90-L98

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_8d.hex_a2.Def_CountedToPadded_Defs
import Definitions.hex_5d.hex_5c.Def_ToTuring_Lib_Nat1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Definitions.hex_db.hex_bb.Def_CountedToPadded_Need
set_option autoImplicit false
section
section
open QueryMachines QueryMachines.Bridge QueryMachines.Bridge.Proof
open Groundwork PaddedDescent.F Printed CliqueLevels

theorem QueryMachines.Bridge.Proof.size_le_log {m : ℕ} (hm : 1 ≤ m) : (Nat.size m : ℝ) ≤ Real.logb 2 m + 1 := by sorry
