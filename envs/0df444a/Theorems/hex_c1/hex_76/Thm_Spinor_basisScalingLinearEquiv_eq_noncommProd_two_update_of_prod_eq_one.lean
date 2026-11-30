-- Prove2me | Theorems.hex_c1.hex_76.Thm_Spinor_basisScalingLinearEquiv_eq_noncommProd_two_update_of_prod_eq_one
-- name    : Spinor.basisScalingLinearEquiv_eq_noncommProd_two_update_of_prod_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:02:23.062016+00:00
-- url     : https://prove2.me/theorems/c1767d08-92b4-535f-bd9c-c79b39ee9e7d
-- title:
--   Spinor: basis Scaling Linear Equiv eq noncomm Prod two update of prod eq one
-- statement:
--   A determinant-one basis scaling factors as the noncommutative product of the canonical `2×2`
--   determinant-one blocks supported on a distinguished basis line and each other basis line.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2990-L3011
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2990-L3011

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
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Invertible (2 : K)]

theorem Spinor.basisScalingLinearEquiv_eq_noncommProd_two_update_of_prod_eq_one
    (b : Module.Basis ι K W) (i : ι) (t : ι → Kˣ)
    (hprod : (∏ j, t j) = 1) :
    basisScalingLinearEquiv (K := K) (W := W) b t =
      (Finset.univ.erase i).noncommProd
        (fun j =>
          basisScalingLinearEquiv (K := K) (W := W) b
            (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹))
        (basisScalingLinearEquiv_two_update_pairwise (K := K) (W := W) (b := b) (i := i) (t := t)) := by sorry
