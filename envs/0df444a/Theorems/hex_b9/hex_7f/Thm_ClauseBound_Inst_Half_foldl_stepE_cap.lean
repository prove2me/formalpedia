-- Prove2me | Theorems.hex_b9.hex_7f.Thm_ClauseBound_Inst_Half_foldl_stepE_cap
-- name    : ClauseBound.Inst.Half.foldl_stepE_cap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T20:17:49.016114+00:00
-- url     : https://prove2.me/theorems/b97f2e1c-1ca0-4dc2-9769-05ee66efa27d
-- title:
--   Half: foldl step E cap
-- statement:
--   The first j steps of round k + 1 with the pad.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/HalfPart.lean#L327-L339
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/HalfPart.lean#L327-L339

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_a2.hex_c9.Def_ClauseBound_Part_ListP
import Definitions.hex_54.hex_18.Def_ClauseBound_Part_Bits
import Definitions.hex_bc.hex_9d.Def_ClauseBound_Boson_Basic
import Definitions.hex_fc.hex_15.Def_PaddedDescent_F_Fuel
import Definitions.hex_01.hex_3e.Def_ClauseBound_Inst_HalfPart
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.map


set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Half
open Groundwork PaddedDescent.F ClauseBound.Part Partitions Finset

theorem ClauseBound.Inst.Half.foldl_stepE_cap {pad : U} {W : ℕ} (hp : (7 * W + 10) * ∑ E ∈ range (W + 1), p E ≤ pad.length) (k j : ℕ) (hj : j ≤ W + 1) :
    (List.range j).foldl (fun new E => cap pad [] (stepE (k + 1) (tabK W k) new E)) (cap pad [] []) =
      (List.range j).map fun E => partsLe E (k + 1) := by sorry
