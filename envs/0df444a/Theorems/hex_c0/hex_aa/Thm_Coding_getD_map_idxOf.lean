-- Prove2me | Theorems.hex_c0.hex_aa.Thm_Coding_getD_map_idxOf
-- name    : Coding.getD_map_idxOf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T04:05:10.366669+00:00
-- url     : https://prove2.me/theorems/c0aa28fd-ad99-4ee0-babf-cfd1dd1d14ca
-- title:
--   Coding: get D map idx Of
-- statement:
--   A list of values, read at the position of a member.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Coding/Occ.lean#L72-L75
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Coding/Occ.lean#L72-L75

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_08.hex_69.Def_Coding_OccLinks
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Definitions.hex_55.hex_4f.Def_Eight_ViaGrouping_SatPsi
import Mathlib.Tactic.Ring
import Definitions.hex_67.hex_a8.Def_Coding_Occ
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_df.hex_ff.Thm_Groundwork_PolyT_idxOf
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.idxOf
attribute [local fun_prop] Groundwork.PolyT.map


set_option autoImplicit false
section
section
open Coding
open Finset Groundwork Groundwork.Prog Groundwork.Prog.Count Eight.SecNetworks Eight.ViaGrouping
variable {g : ℕ} {Φ : Fml}

theorem Coding.getD_map_idxOf {α : Type} [BEq α] [LawfulBEq α] (f : α → Bool) {l : List α} {x : α} (hx : x ∈ l) : (l.map f).getD (l.idxOf x) false = f x := by sorry
