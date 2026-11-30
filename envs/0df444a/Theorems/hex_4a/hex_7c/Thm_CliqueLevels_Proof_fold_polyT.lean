-- Prove2me | Theorems.hex_4a.hex_7c.Thm_CliqueLevels_Proof_fold_polyT
-- name    : CliqueLevels.Proof.fold_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T21:43:26.908355+00:00
-- url     : https://prove2.me/theorems/4a7cd201-5a40-4e5c-b87f-23af1e2b0b7a
-- title:
--   Proof: fold poly T
-- statement:
--   The rounds are computed in polynomial time.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedToPadded/GenLevels.lean#L123-L132
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedToPadded/GenLevels.lean#L123-L132

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_1b.hex_bb.Def_CountedToPadded_GenLevelsDefs
import Definitions.hex_cf.hex_56.Def_ToTuring_Lib_Nat2
import Definitions.hex_2b.hex_3b.Def_ToTuring_Lib_List1b
import Definitions.hex_87.hex_77.Def_ToTuring_Closure_Fold
import Definitions.hex_14.hex_15.Def_ToTuring_Closure_Cases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_0b.hex_47.Def_CountedToPadded_GenLevels
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open CliqueLevels CliqueLevels.Proof
open Groundwork Printed

theorem CliqueLevels.Proof.fold_polyT (x₀ : ℕ) : PolyT fun p : List Unit × List Unit =>
    p.1.foldl (fun s _ => roundUnder p.2.length s) (if 2 ^ x₀ ≤ p.2.length then some (2 ^ x₀, 2 ^ x₀) else none) := by sorry
