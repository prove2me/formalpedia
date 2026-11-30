-- Prove2me | Theorems.hex_6d.hex_ae.Thm_Groundwork_Sparsify_polyT_subP
-- name    : Groundwork.Sparsify.polyT_subP
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T19:31:06.061188+00:00
-- url     : https://prove2.me/theorems/6dae3318-d3f6-45f5-9037-ca0ddd218901
-- title:
--   Sparsify: poly T sub P
-- statement:
--   The Sparsify construction uses the poly T sub P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/ToTuring/Poly/Sparsify.lean#L22-L23
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/ToTuring/Poly/Sparsify.lean#L22-L23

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

theorem Groundwork.Sparsify.polyT_subP {D C : α → PCl} (hD : PolyT D) (hC : PolyT C) : PolyT fun x => subP (D x) (C x) := by sorry
