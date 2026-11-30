-- Prove2me | Theorems.hex_a0.hex_bb.Thm_Spinor_dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_mem_spin_range_of_prod_eq_sq_of_two_lt_card
-- name    : Spinor.dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_mem_spin_range_of_prod_eq_sq_of_two_lt_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:03:13.747515+00:00
-- url     : https://prove2.me/theorems/a0bb7d2b-0888-5aa7-a206-4f3e7fcd326f
-- title:
--   Spinor: dual Prod Special Orthogonal Of basis Scaling Linear Equiv mem spin range of prod eq sq of two lt card
-- statement:
--   A square-determinant basis scaling in split rank at least three lies in the spin image.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L5404-L5441
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L5404-L5441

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

theorem Spinor.dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_mem_spin_range_of_prod_eq_sq_of_two_lt_card
    {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (hcard : 2 < Fintype.card ι)
    (b : Module.Basis ι K W) (i : ι) (t : ι → Kˣ) (u : Kˣ)
    (hprod : (∏ j, t j) = u ^ 2) :
    dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (basisScalingLinearEquiv (K := K) (W := W) b t) ∈
      MonoidHom.range
        (spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W)) := by sorry
