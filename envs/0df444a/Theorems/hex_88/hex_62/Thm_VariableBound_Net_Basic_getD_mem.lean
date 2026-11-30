-- Prove2me | Theorems.hex_88.hex_62.Thm_VariableBound_Net_Basic_getD_mem
-- name    : VariableBound.Net.Basic.getD_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T00:18:38.258469+00:00
-- url     : https://prove2.me/theorems/8862571b-caf9-46e5-81ca-0052a2822dd3
-- title:
--   Basic: get D mem
-- statement:
--   Check number j < r is a member of the list of checks.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/Basic.lean#L73-L74
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/Basic.lean#L73-L74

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

theorem VariableBound.Net.Basic.getD_mem {j : ℕ} (h : j < D.2.length) : D.2.getD j [] ∈ D.2 := by sorry
