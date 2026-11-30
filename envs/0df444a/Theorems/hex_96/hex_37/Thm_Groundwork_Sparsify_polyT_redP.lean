-- Prove2me | Theorems.hex_96.hex_37.Thm_Groundwork_Sparsify_polyT_redP
-- name    : Groundwork.Sparsify.polyT_redP
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T19:31:47.609839+00:00
-- url     : https://prove2.me/theorems/9637d456-2d6d-41d6-bde1-677381611080
-- title:
--   Sparsify: poly T red P
-- statement:
--   The Sparsify construction uses the poly T red P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/ToTuring/Poly/Sparsify.lean#L32-L33
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/ToTuring/Poly/Sparsify.lean#L32-L33

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_46.hex_88.Def_StepMachines_Math_SparsifyProg
import Definitions.hex_24.hex_a5.Def_ToTuring_Lib_List3
import Definitions.hex_16.hex_f7.Def_ToTuring_Poly_Sparsify
set_option autoImplicit false
section
section
open Groundwork Groundwork.Sparsify
variable {α : Type} [Enc α]

theorem Groundwork.Sparsify.polyT_redP {s : α → PFml} (hs : PolyT s) : PolyT fun x => redP (s x) := by sorry
