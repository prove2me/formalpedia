-- Prove2me | Theorems.hex_af.hex_7e.Thm_Spinor_wedgeAction_sq_apply_of_totallyIsotropic
-- name    : Spinor.wedgeAction_sq_apply_of_totallyIsotropic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:17:33.302473+00:00
-- url     : https://prove2.me/theorems/af7e2f68-6b43-566c-8a66-53543de80cb9
-- title:
--   Spinor: wedge Action sq apply of totally Isotropic
-- statement:
--   The Spinor construction uses the wedge Action sq apply of totally Isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L279-L283
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L279-L283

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

theorem Spinor.wedgeAction_sq_apply_of_totallyIsotropic {Q : QuadraticForm K V} {W : Submodule K V}
    (hW : Q.IsTotallyIsotropic W) (w : W) (x : IsotropicExteriorModel (K := K) W) :
    wedgeAction (K := K) W w (wedgeAction (K := K) W w x) = Q w • x := by sorry
