-- Prove2me | Theorems.hex_8d.hex_b4.Thm_CircuitLowerBound_Clause_timeBit_polyT
-- name    : CircuitLowerBound.Clause.timeBit_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T20:46:15.305366+00:00
-- url     : https://prove2.me/theorems/8db46cb6-4354-43b6-a95a-672a7c80a16c
-- title:
--   Clause: time Bit poly T
-- statement:
--   The Clause construction uses the time Bit poly T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Clause.lean#L633-L634
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Clause.lean#L633-L634

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_54.hex_f4.Def_CircuitLowerBound_Circ_Blocks
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_c2.hex_c4.Def_ToTuring_Poly_Words
import Mathlib.Tactic
import Definitions.hex_81.hex_5b.Def_CircuitLowerBound_Circ_Clause
set_option autoImplicit false
section
section
open CircuitLowerBound CircuitLowerBound.Clause
open ENP Groundwork CircuitLowerBound.Blocks
variable {α : Type} [Enc α]

theorem CircuitLowerBound.Clause.timeBit_polyT {bq a i : α → ℕ} (h1 : PolyT bq) (h2 : PolyT a) (h3 : PolyT i) : PolyT fun x => timeBit (bq x) (a x) (i x) := by sorry
