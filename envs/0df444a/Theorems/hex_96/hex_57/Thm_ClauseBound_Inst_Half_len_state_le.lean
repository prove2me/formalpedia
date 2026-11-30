-- Prove2me | Theorems.hex_96.hex_57.Thm_ClauseBound_Inst_Half_len_state_le
-- name    : ClauseBound.Inst.Half.len_state_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T20:01:16.221968+00:00
-- url     : https://prove2.me/theorems/9657c42c-649b-4755-9397-b2f5a386e8e8
-- title:
--   Half: len state le
-- statement:
--   All states of the computation of the table have words of length at most (7W + 10)·Σ_{E ≤ W}
--   p(E).
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/HalfPart.lean#L313-L324
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/HalfPart.lean#L313-L324

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_a2.hex_c9.Def_ClauseBound_Part_ListP
import Definitions.hex_54.hex_18.Def_ClauseBound_Part_Bits
import Definitions.hex_bc.hex_9d.Def_ClauseBound_Boson_Basic
import Definitions.hex_fc.hex_15.Def_PaddedDescent_F_Fuel
import Definitions.hex_01.hex_3e.Def_ClauseBound_Inst_HalfPart
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
attribute [local fun_prop] Groundwork.PolyT.map


set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Half
open Groundwork PaddedDescent.F ClauseBound.Part Partitions Finset

theorem ClauseBound.Inst.Half.len_state_le (W k j : ℕ) (hj : j ≤ W + 1) :
    len ((List.range j).map fun E => partsLe E k) ≤ (7 * W + 10) * ∑ E ∈ range (W + 1), p E := by sorry
