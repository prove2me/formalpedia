-- Prove2me | Theorems.hex_7c.hex_c0.Thm_Spinor_spinLinearRepresentation_eq_one_of_coe_eq_algebraMap
-- name    : Spinor.spinLinearRepresentation_eq_one_of_coe_eq_algebraMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:01:35.254545+00:00
-- url     : https://prove2.me/theorems/7cc00c6e-eb62-56ae-a2c9-0d8f9efa97ac
-- title:
--   Spinor: spin Linear Representation eq one of coe eq algebra Map
-- statement:
--   Scalar spin elements act trivially on the ambient linear representation.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L579-L597
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L579-L597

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

theorem Spinor.spinLinearRepresentation_eq_one_of_coe_eq_algebraMap (x : spinGroup Q) (r : R)
    (hx : (x : CliffordAlgebra Q) = algebraMap R (CliffordAlgebra Q) r) :
    spinLinearRepresentation (Q := Q) x = 1 := by sorry
