-- Prove2me | Theorems.hex_9e.hex_e8.Thm_Groundwork_PolyT_congr
-- name    : Groundwork.PolyT.congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:45:07.445827+00:00
-- url     : https://prove2.me/theorems/9ee85561-0e87-4b26-ba8c-495766a06de4
-- title:
--   Poly T: congr
-- statement:
--   PolyT passes to a function with the same values.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/ToTuring/PolyT.lean#L80-L82
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/ToTuring/PolyT.lean#L80-L82

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_16.hex_26.Def_ToTuring_Enc
import Definitions.hex_2d.hex_dc.Def_ToTuring_TM_Ops
import Definitions.hex_2a.hex_33.Def_ToTuring_Bound
import Mathlib.Tactic.FunProp
import Definitions.hex_bc.hex_a8.Def_ToTuring_PolyT
set_option autoImplicit false
section
section
open Groundwork
open TM

theorem Groundwork.PolyT.congr {α β : Type} [Enc α] [Enc β] {f g : α → β} (h : PolyT f) (e : ∀ x, f x = g x) : PolyT g := by sorry
