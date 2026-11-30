-- Prove2me | Theorems.hex_d4.hex_ad.Thm_GeneralPieces_Ring_nordQ_cons_neg
-- name    : GeneralPieces.Ring.nordQ_cons_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:31:40.644051+00:00
-- url     : https://prove2.me/theorems/d4ad6153-b04e-4dee-8923-b3371c84fc4b
-- title:
--   Ring: nord Q cons neg
-- statement:
--   A negative index: one more multiplication, applied last.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Ring/Bridge.lean#L124-L128
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Ring/Bridge.lean#L124-L128

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_02.hex_ab.Def_GeneralPieces_Ring_Defs
import Definitions.hex_1e.hex_37.Def_ClauseBound_Boson_Text
import Mathlib.RingTheory.Derivation.Lie
import Definitions.hex_49.hex_52.Def_GeneralPieces_Ring_Bridge
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Ring
open AppHalfPieces MvPolynomial Finset

theorem GeneralPieces.Ring.nordQ_cons_neg {k : ℤ} (hk : k < 0) (ks : List ℤ) (f : V) : nordQ (k :: ks) f = X (pn k) * nordQ ks f := by sorry
