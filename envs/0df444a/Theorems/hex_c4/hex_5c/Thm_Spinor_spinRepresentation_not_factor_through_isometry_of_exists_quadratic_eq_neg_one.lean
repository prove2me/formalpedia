-- Prove2me | Theorems.hex_c4.hex_5c.Thm_Spinor_spinRepresentation_not_factor_through_isometry_of_exists_quadratic_eq_neg_one
-- name    : Spinor.spinRepresentation_not_factor_through_isometry_of_exists_quadratic_eq_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:19:36.191565+00:00
-- url     : https://prove2.me/theorems/c45c872b-92e0-55fe-8659-cba5979ea343
-- title:
--   Spinor: spin Representation not factor through isometry of exists quadratic eq neg one
-- statement:
--   If the quadratic form represents `-1` and `-1 ≠ 1`, the spin representation cannot factor
--   through the ambient isometry representation.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L5502-L5512
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L5502-L5512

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

theorem Spinor.spinRepresentation_not_factor_through_isometry_of_exists_quadratic_eq_neg_one
    (hQ : ∃ m, Q m = -1) (hneq : (-1 : R) ≠ 1) :
    ¬ ∃ ρ : Q.IsometryEquiv Q →* Module.End R (SpinorModule (R := R) (M := M) Q),
        spinRepresentation Q = ρ.comp (spinIsometryRepresentation (Q := Q)) := by sorry
