-- Prove2me | Theorems.hex_8d.hex_1c.Thm_GeneralPieces_Pcs_isInt_y
-- name    : GeneralPieces.Pcs.isInt_y
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T17:23:54.779796+00:00
-- url     : https://prove2.me/theorems/8d1c491b-81a2-47be-80cd-71747b1b9d19
-- title:
--   Pcs: is Int y
-- statement:
--   The Pcs construction uses the is Int y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Ring/Pieces.lean#L165-L169
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Ring/Pieces.lean#L165-L169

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

theorem GeneralPieces.Pcs.isInt_y (n : ℕ+) : IsInt (y n) := by sorry
