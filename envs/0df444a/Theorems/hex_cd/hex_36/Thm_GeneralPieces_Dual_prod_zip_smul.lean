-- Prove2me | Theorems.hex_cd.hex_36.Thm_GeneralPieces_Dual_prod_zip_smul
-- name    : GeneralPieces.Dual.prod_zip_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T20:35:07.032383+00:00
-- url     : https://prove2.me/theorems/cd36b4f8-003c-469f-908a-5b03c1272af3
-- title:
--   Dual: prod zip smul
-- statement:
--   The Dual construction uses the prod zip smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Ring/Dual.lean#L164-L176
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Ring/Dual.lean#L164-L176

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_19.hex_a4.Def_GeneralPieces_Ring_Op
import Definitions.hex_13.hex_45.Def_ClauseBound_Boson_Dual
import Definitions.hex_ac.hex_88.Def_GeneralPieces_Ring_Dual
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Dual
open Finset MvPolynomial AppHalfPieces

theorem GeneralPieces.Dual.prod_zip_smul (c : ℕ+ → ℕ → ℚ) (g : ℕ → ℕ+) (μ : List ℕ+) (js : List ℕ) (hl : js.length = μ.length) :
    (List.zipWith (fun n j => c n j • (X (g j) : V)) μ js).prod = (List.zipWith c μ js).prod • tpow ((js.map g : List ℕ+) : Multiset ℕ+) := by sorry
