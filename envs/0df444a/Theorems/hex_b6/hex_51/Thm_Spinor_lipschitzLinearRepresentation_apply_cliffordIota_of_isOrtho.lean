-- Prove2me | Theorems.hex_b6.hex_51.Thm_Spinor_lipschitzLinearRepresentation_apply_cliffordIota_of_isOrtho
-- name    : Spinor.lipschitzLinearRepresentation_apply_cliffordIota_of_isOrtho
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:03:36.520642+00:00
-- url     : https://prove2.me/theorems/b65156b9-c185-5f0b-847a-3d5caf50d965
-- title:
--   Spinor: lipschitz Linear Representation apply clifford Iota of is Ortho
-- statement:
--   The ambient Lipschitz action of an invertible vector acts by negation on vectors orthogonal to
--   it.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L950-L954
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L950-L954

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

theorem Spinor.lipschitzLinearRepresentation_apply_cliffordIota_of_isOrtho
    (a b : M) [Invertible (Q a)] (hab : Q.IsOrtho a b) :
    lipschitzLinearRepresentation (Q := Q) (cliffordIotaLipschitz (Q := Q) a) b = -b := by sorry
