-- Prove2me | Theorems.hex_da.hex_2d.Thm_GeneralPieces_GenF_coeff_bil
-- name    : GeneralPieces.GenF.coeff_bil
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:32:13.904197+00:00
-- url     : https://prove2.me/theorems/da2d0a2a-2704-4d5b-9908-f3d9e47c8716
-- title:
--   Gen F: coeff bil
-- statement:
--   The Gen F construction uses the coeff bil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/GenF/Bra.lean#L91-L92
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/GenF/Bra.lean#L91-L92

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
variable {R : Type}

theorem GeneralPieces.GenF.coeff_bil [Semiring R] (q : X → X → R) (α : X →₀ ℕ) :
    MvPowerSeries.coeff α (bil q) = if α.degree = 2 then ∑ i ∈ α.support, ∑ i' ∈ α.support, q i i' else 0 := by sorry
