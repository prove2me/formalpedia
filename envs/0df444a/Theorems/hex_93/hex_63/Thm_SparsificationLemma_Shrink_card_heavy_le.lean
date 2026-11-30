-- Prove2me | Theorems.hex_93.hex_63.Thm_SparsificationLemma_Shrink_card_heavy_le
-- name    : SparsificationLemma.Shrink.card_heavy_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:51:20.572259+00:00
-- url     : https://prove2.me/theorems/93630aaf-423e-4ae6-a880-de291eb3bb72
-- title:
--   Shrink: card heavy le
-- statement:
--   The second child has at most as many clauses as F.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Shrink.lean#L52-L61
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Shrink.lean#L52-L61

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_93.hex_bd.Def_SparsificationLemma_Defs
import Definitions.hex_97.hex_51.Def_CountKSat_ProgC
import Definitions.hex_ed.hex_33.Def_SparsifyWidthK_SetAlg
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Definitions.hex_9c.hex_7f.Def_SparsificationLemma_Shrink
import Theorems.hex_06.hex_a4.Thm_WidthK_Node_heavy

set_option autoImplicit false
section
section
open SparsificationLemma
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog WidthK.ProgMain CountKSat
open SparsificationLemma.Shrink
variable {α : Type} [DecidableEq α] {θ : ℕ → ℕ} {F : Finset (Finset α)} {j : ℕ} {H : Finset α}

theorem SparsificationLemma.Shrink.card_heavy_le (hF : Reduced F) (h : Heart θ F j H) : (heavy F j H).card ≤ F.card := by sorry
