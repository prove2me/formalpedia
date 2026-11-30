-- Prove2me | Theorems.hex_7a.hex_44.Thm_GeneralPieces_GenF_lin1_tT
-- name    : GeneralPieces.GenF.lin1_tT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T17:06:06.446998+00:00
-- url     : https://prove2.me/theorems/7a44102b-1d1b-4ae6-beab-1fa7ea77b646
-- title:
--   Gen F: lin1 t T
-- statement:
--   The Gen F construction uses the lin1 t T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/GenF/Bra.lean#L236-L242
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/GenF/Bra.lean#L236-L242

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

theorem GeneralPieces.GenF.lin1_tT (k : ℕ) : Lin1 (tT k) := by sorry
