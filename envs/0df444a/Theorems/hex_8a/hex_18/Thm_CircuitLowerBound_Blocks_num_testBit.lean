-- Prove2me | Theorems.hex_8a.hex_18.Thm_CircuitLowerBound_Blocks_num_testBit
-- name    : CircuitLowerBound.Blocks.num_testBit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T18:04:51.40418+00:00
-- url     : https://prove2.me/theorems/8a18721d-e88d-4e7c-9357-e156b9d9662a
-- title:
--   Blocks: num test Bit
-- statement:
--   The Blocks construction uses the num test Bit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Blocks.lean#L268-L273
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Blocks.lean#L268-L273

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

theorem CircuitLowerBound.Blocks.num_testBit (x w : ℕ) : num x.testBit w = x % 2 ^ w := by sorry
