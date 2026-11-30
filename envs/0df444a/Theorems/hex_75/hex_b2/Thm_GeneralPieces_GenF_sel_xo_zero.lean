-- Prove2me | Theorems.hex_75.hex_b2.Thm_GeneralPieces_GenF_sel_xo_zero
-- name    : GeneralPieces.GenF.sel_xo_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T17:05:36.388256+00:00
-- url     : https://prove2.me/theorems/75b2d49e-a9e6-4d78-b9d9-360e7e4610d7
-- title:
--   Gen F: sel xo zero
-- statement:
--   The Gen F construction uses the sel xo zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/GenF/Bra.lean#L46-L47
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/GenF/Bra.lean#L46-L47

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_a6.hex_ac.Def_GeneralPieces_GenF_Defs
import Definitions.hex_51.hex_23.Def_GeneralPieces_GenF_Coeff
import Definitions.hex_0f.hex_65.Def_GeneralPieces_GenF_Bra
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson LaurentPolynomial
variable {R : Type} [Zero R]

theorem GeneralPieces.GenF.sel_xo_zero (rd : Bool) (f g : ℕ → R) : sel rd f g (xo rd 0) = 0 := by sorry
