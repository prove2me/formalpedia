-- Prove2me | Theorems.hex_50.hex_04.Thm_GeneralPieces_Series_ev_W
-- name    : GeneralPieces.Series.ev_W
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:06:41.181221+00:00
-- url     : https://prove2.me/theorems/50048c8c-9acb-43e4-9294-509b9654d654
-- title:
--   Series: ev W
-- statement:
--   The Series construction uses the ev W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Series/OneLaurent.lean#L56-L58
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Series/OneLaurent.lean#L56-L58

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_42.hex_bb.Def_GeneralPieces_Series_Expansion
import Definitions.hex_1d.hex_f0.Def_GeneralPieces_Series_OneLaurent
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Series
open ClauseBound.Boson
variable {a b : List ℕ} {G : ℚ} {π σ : Multiset ℕ}

theorem GeneralPieces.Series.ev_W (x y : ℤ) : ev (W x y) = 1 := by sorry
