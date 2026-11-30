-- Prove2me | Theorems.hex_84.hex_55.Thm_ClauseBound_Inst_Half_len_map_partsLe_le
-- name    : ClauseBound.Inst.Half.len_map_partsLe_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T20:17:45.782999+00:00
-- url     : https://prove2.me/theorems/84557eb5-54ee-4b92-a679-8d1b77162aa4
-- title:
--   Half: len map parts Le le
-- statement:
--   The word of the first j entries of the table after round k.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/HalfPart.lean#L295-L309
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/HalfPart.lean#L295-L309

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

theorem ClauseBound.Inst.Half.len_map_partsLe_le (W k j : ℕ) (hj : j ≤ W + 1) :
    len ((List.range j).map fun E => partsLe E k) ≤ (7 * W + 8) * ∑ E ∈ range j, p E + 2 := by sorry
