-- Prove2me | Theorems.hex_8e.hex_81.Thm_Spinor_linearEquiv_eq_list_basisTransvection_mul_basisScalingLinearEquiv_mul_list_basisTransvection_of_det_eq_sq
-- name    : Spinor.linearEquiv_eq_list_basisTransvection_mul_basisScalingLinearEquiv_mul_list_basisTransvection_of_det_eq_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:02:24.568415+00:00
-- url     : https://prove2.me/theorems/8e81293f-dae8-5124-bc41-1198e7682b8f
-- title:
--   Spinor: linear Equiv eq list basis Transvection mul basis Scaling Linear Equiv mul list basis Transvection of det eq sq
-- statement:
--   Relative to a chosen basis, any linear equivalence with square determinant factors as basis
--   transvections, a basis scaling with the same square determinant, and basis transvections.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3189-L3247
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3189-L3247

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
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Invertible (2 : K)]

theorem Spinor.linearEquiv_eq_list_basisTransvection_mul_basisScalingLinearEquiv_mul_list_basisTransvection_of_det_eq_sq
    (b : Module.Basis ι K W) (e : W ≃ₗ[K] W) (u : Kˣ)
    (hdet : LinearEquiv.det e = u ^ 2) :
    ∃ (L L' : List (Matrix.TransvectionStruct ι K)) (t : ι → Kˣ),
      (∏ j, t j) = u ^ 2 ∧
      e =
        (L.map (basisTransvectionLinearEquiv (K := K) (W := W) b)).prod *
          basisScalingLinearEquiv (K := K) (W := W) b t *
          (L'.map (basisTransvectionLinearEquiv (K := K) (W := W) b)).prod := by sorry
