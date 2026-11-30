-- Prove2me | Theorems.hex_6a.hex_f7.Thm_Spinor_dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_of_square_surjective_of_two_lt_card
-- name    : Spinor.dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_of_square_surjective_of_two_lt_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:19:33.291243+00:00
-- url     : https://prove2.me/theorems/6af7744e-6958-5bed-9e34-f00bec2309c5
-- title:
--   Spinor: dual Prod Special Orthogonal Of Linear Equiv mem spin range of square surjective of two lt card
-- statement:
--   If every unit is a square, then every higher-rank Levi element lies in the spin image in split
--   rank at least three.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L5485-L5498
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L5485-L5498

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

theorem Spinor.dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_of_square_surjective_of_two_lt_card
    {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (hsq : Function.Surjective (powMonoidHom (α := Kˣ) 2))
    (hcard : 2 < Fintype.card ι)
    (b : Module.Basis ι K W) (i : ι) (e : W ≃ₗ[K] W) :
    dualProdSpecialOrthogonalOfLinearEquiv (K := K) e ∈
      MonoidHom.range
        (spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W)) := by sorry
