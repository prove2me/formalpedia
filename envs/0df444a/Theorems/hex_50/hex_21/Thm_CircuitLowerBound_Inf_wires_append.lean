-- Prove2me | Theorems.hex_50.hex_21.Thm_CircuitLowerBound_Inf_wires_append
-- name    : CircuitLowerBound.Inf.wires_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T04:10:01.341778+00:00
-- url     : https://prove2.me/theorems/50214057-b9ef-41db-8ffe-5de99d97e3d2
-- title:
--   Inf: wires append
-- statement:
--   The Inf construction uses the wires append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Inf.lean#L30-L30
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Inf.lean#L30-L30

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_1b.hex_2e.Def_CircuitLowerBoundInfinitelyOftenStatement
import Definitions.hex_af.hex_5b.Def_CircuitLowerBound_Closed
import Mathlib.Tactic
import Definitions.hex_63.hex_47.Def_CircuitLowerBound_Inf
set_option autoImplicit false
section
section
open CircuitLowerBound CircuitLowerBound.Inf
open ENP

theorem CircuitLowerBound.Inf.wires_append (x : List Bool) (C D : Circuit) : wires x (C ++ D) = wires (wires x C) D := by sorry
