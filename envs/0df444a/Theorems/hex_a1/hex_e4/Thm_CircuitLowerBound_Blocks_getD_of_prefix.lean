-- Prove2me | Theorems.hex_a1.hex_e4.Thm_CircuitLowerBound_Blocks_getD_of_prefix
-- name    : CircuitLowerBound.Blocks.getD_of_prefix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T18:04:47.92824+00:00
-- url     : https://prove2.me/theorems/a1e441a4-a38c-4370-a366-10401d64fa45
-- title:
--   Blocks: get D of prefix
-- statement:
--   The Blocks construction uses the get D of prefix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Blocks.lean#L167-L169
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Blocks.lean#L167-L169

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

theorem CircuitLowerBound.Blocks.getD_of_prefix {l₁ l₂ : List Bool} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) : l₂.getD i false = l₁.getD i false := by sorry
