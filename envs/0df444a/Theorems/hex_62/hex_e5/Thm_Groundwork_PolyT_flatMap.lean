-- Prove2me | Theorems.hex_62.hex_e5.Thm_Groundwork_PolyT_flatMap
-- name    : Groundwork.PolyT.flatMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T17:34:39.852218+00:00
-- url     : https://prove2.me/theorems/62e5af97-2d81-4de1-9d27-13b245b22211
-- title:
--   Poly T: flat Map
-- statement:
--   The Poly T construction uses the flat Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/ToTuring/Lib/List1.lean#L150-L162
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/ToTuring/Lib/List1.lean#L150-L162

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_15.hex_f7.Def_ToTuring_Lib_Bool
import Definitions.hex_67.hex_96.Def_ToTuring_Lib_List1
set_option autoImplicit false
section
section
open Groundwork Groundwork.PolyT
variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

theorem Groundwork.PolyT.flatMap {f : α → β → List γ} {l : α → List β} (hf : PolyT fun p : α × β => f p.1 p.2) (hl : PolyT l) :
    PolyT (fun x => (l x).flatMap (f x)) := by sorry
