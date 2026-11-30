-- Prove2me | Theorems.hex_d5.hex_ee.Thm_CircuitLowerBound_Blocks_map_eq_flatMap
-- name    : CircuitLowerBound.Blocks.map_eq_flatMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T18:34:43.263554+00:00
-- url     : https://prove2.me/theorems/d5eeac06-a646-44cf-974e-92f7bf2cf218
-- title:
--   Blocks: map eq flat Map
-- statement:
--   The Blocks construction uses the map eq flat Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Blocks.lean#L133-L136
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Blocks.lean#L133-L136

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_bb.hex_c5.Def_CircuitLowerBound_InterfacesPolyT
import Mathlib.Tactic
import Definitions.hex_54.hex_f4.Def_CircuitLowerBound_Circ_Blocks
set_option autoImplicit false
section
section
open CircuitLowerBound CircuitLowerBound.Blocks
open ENP Groundwork

theorem CircuitLowerBound.Blocks.map_eq_flatMap {α : Type} (g : ℕ → α) (w : ℕ) : (List.range w).map g = (List.range w).flatMap fun i => [g i] := by sorry
