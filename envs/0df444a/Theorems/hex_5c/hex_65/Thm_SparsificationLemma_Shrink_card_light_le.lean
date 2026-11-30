-- Prove2me | Theorems.hex_5c.hex_65.Thm_SparsificationLemma_Shrink_card_light_le
-- name    : SparsificationLemma.Shrink.card_light_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:53:08.511328+00:00
-- url     : https://prove2.me/theorems/5c65b7b1-8389-4ea2-9d9d-77df365c4964
-- title:
--   Shrink: card light le
-- statement:
--   The first child has at most as many clauses as F.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Shrink.lean#L36-L49
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Shrink.lean#L36-L49

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_93.hex_bd.Def_SparsificationLemma_Defs
import Definitions.hex_97.hex_51.Def_CountKSat_ProgC
import Definitions.hex_ed.hex_33.Def_SparsifyWidthK_SetAlg
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Definitions.hex_9c.hex_7f.Def_SparsificationLemma_Shrink
import Theorems.hex_73.hex_5a.Thm_WidthK_Node_light

set_option autoImplicit false
section
section
open SparsificationLemma
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog WidthK.ProgMain CountKSat
open SparsificationLemma.Shrink
variable {α : Type} [DecidableEq α] {θ : ℕ → ℕ} {F : Finset (Finset α)} {j : ℕ} {H : Finset α}

theorem SparsificationLemma.Shrink.card_light_le (hθ : ∀ i, 1 ≤ θ i) (hF : Reduced F) (h : Heart θ F j H) : (light F H).card ≤ F.card := by sorry
