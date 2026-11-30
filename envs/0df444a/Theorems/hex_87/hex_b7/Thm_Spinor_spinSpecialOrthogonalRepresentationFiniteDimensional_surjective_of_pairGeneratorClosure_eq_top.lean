-- Prove2me | Theorems.hex_87.hex_b7.Thm_Spinor_spinSpecialOrthogonalRepresentationFiniteDimensional_surjective_of_pairGeneratorClosure_eq_top
-- name    : Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_surjective_of_pairGeneratorClosure_eq_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:01:53.57214+00:00
-- url     : https://prove2.me/theorems/87b7bc98-282c-5322-99e7-6052fc734eb2
-- title:
--   Spinor: spin Special Orthogonal Representation Finite Dimensional surjective of pair Generator Closure eq top
-- statement:
--   Surjectivity of the ambient spin covering map reduces to showing that the canonical
--   two-reflection lifts generate `SO(V,Q)`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L1665-L1675
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L1665-L1675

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
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]

theorem Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_surjective_of_pairGeneratorClosure_eq_top
    (hgen : Subgroup.closure (spinSpecialOrthogonalPairGeneratorSet (Q := Q)) = ⊤) :
    Function.Surjective (spinSpecialOrthogonalRepresentationFiniteDimensional (Q := Q)) := by sorry
