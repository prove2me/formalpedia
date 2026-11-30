-- Prove2me | Theorems.hex_6d.hex_a0.Thm_VariableBound_Net_Basic_exists_obAt
-- name    : VariableBound.Net.Basic.exists_obAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T01:57:47.331435+00:00
-- url     : https://prove2.me/theorems/6da05526-a00a-4a04-835d-9ed81ba04cc4
-- title:
--   Basic: exists ob At
-- statement:
--   Every object stands at some place of the list.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/Basic.lean#L53-L55
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/Basic.lean#L53-L55

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_84.hex_64.Def_VariableBound_Net_Defs
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Finset.Card
import Definitions.hex_23.hex_47.Def_VariableBound_Net_Basic
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open VariableBound VariableBound.Net VariableBound.Net.Basic
open Groundwork Groundwork.Prog PaddedDescent.F
open PaddedDescent.F.Mark (Cl qv vio WfL occ)
variable {k g n : ℕ} {D : Dat}

theorem VariableBound.Net.Basic.exists_obAt {x : ℕ × ℕ × ℕ} (h : x ∈ objs D) : ∃ o < (objs D).length, obAt D o = x := by sorry
