-- Prove2me | Theorems.hex_87.hex_32.Thm_GeneralPieces_Pcs_Le_sum
-- name    : GeneralPieces.Pcs.Le.sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:29:49.627919+00:00
-- url     : https://prove2.me/theorems/8732ce54-106b-4dc5-8225-e22495e9c195
-- title:
--   Le: sum
-- statement:
--   The Le construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Ring/Pieces.lean#L58-L64
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Ring/Pieces.lean#L58-L64

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9c.hex_e7.Def_GeneralPieces_Ring_LemmaQ
import Definitions.hex_da.hex_3f.Def_GeneralPieces_Ring_Pieces
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Pcs
open AppHalfPieces MvPolynomial Finset GeneralPieces.Ring GeneralPieces.LemQ

theorem GeneralPieces.Pcs.Le.sum {ι : Type} {h : ℕ} (s : Finset ι) {F : ι → V} (hF : ∀ i ∈ s, Le h (F i)) : Le h (∑ i ∈ s, F i) := by sorry
