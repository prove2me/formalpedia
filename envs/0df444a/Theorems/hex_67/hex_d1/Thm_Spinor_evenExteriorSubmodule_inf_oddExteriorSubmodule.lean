-- Prove2me | Theorems.hex_67.hex_d1.Thm_Spinor_evenExteriorSubmodule_inf_oddExteriorSubmodule
-- name    : Spinor.evenExteriorSubmodule_inf_oddExteriorSubmodule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:17:35.798206+00:00
-- url     : https://prove2.me/theorems/67d17fb1-fea4-5186-b8f0-c9f7a81c584b
-- title:
--   Spinor: even Exterior Submodule inf odd Exterior Submodule
-- statement:
--   The Spinor construction uses the even Exterior Submodule inf odd Exterior Submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L424-L426
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L424-L426

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]

theorem Spinor.evenExteriorSubmodule_inf_oddExteriorSubmodule (W : Submodule K V) :
    evenExteriorSubmodule (K := K) W ⊓ oddExteriorSubmodule (K := K) W = ⊥ := by sorry
