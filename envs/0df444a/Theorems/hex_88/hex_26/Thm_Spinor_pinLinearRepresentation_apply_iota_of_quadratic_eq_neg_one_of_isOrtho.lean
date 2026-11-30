-- Prove2me | Theorems.hex_88.hex_26.Thm_Spinor_pinLinearRepresentation_apply_iota_of_quadratic_eq_neg_one_of_isOrtho
-- name    : Spinor.pinLinearRepresentation_apply_iota_of_quadratic_eq_neg_one_of_isOrtho
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:03:38.090393+00:00
-- url     : https://prove2.me/theorems/8826fbeb-b3bb-56ca-9468-fb95e6b9aed5
-- title:
--   Spinor: pin Linear Representation apply iota of quadratic eq neg one of is Ortho
-- statement:
--   The ambient pin action of a norm-`-1` vector acts by negation on vectors orthogonal to it.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L1129-L1134
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L1129-L1134

import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]

theorem Spinor.pinLinearRepresentation_apply_iota_of_quadratic_eq_neg_one_of_isOrtho
    (a b : M) (hq : Q a = -1) (hab : Q.IsOrtho a b) :
    pinLinearRepresentation (Q := Q)
        ⟨CliffordAlgebra.ι Q a, iota_mem_pinGroup_of_quadratic_eq_neg_one (Q := Q) a hq⟩ b = -b := by sorry
