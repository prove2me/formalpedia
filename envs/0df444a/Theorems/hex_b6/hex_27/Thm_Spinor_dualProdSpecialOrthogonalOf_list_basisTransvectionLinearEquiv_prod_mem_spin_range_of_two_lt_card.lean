-- Prove2me | Theorems.hex_b6.hex_27.Thm_Spinor_dualProdSpecialOrthogonalOf_list_basisTransvectionLinearEquiv_prod_mem_spin_range_of_two_lt_card
-- name    : Spinor.dualProdSpecialOrthogonalOf_list_basisTransvectionLinearEquiv_prod_mem_spin_range_of_two_lt_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:03:11.473947+00:00
-- url     : https://prove2.me/theorems/b62786e4-998a-5e85-b25e-d7367b908312
-- title:
--   Spinor: dual Prod Special Orthogonal Of list basis Transvection Linear Equiv prod mem spin range of two lt card
-- statement:
--   Products of basis transvections in split rank at least three lie in the spin image.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L5355-L5374
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L5355-L5374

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

theorem Spinor.dualProdSpecialOrthogonalOf_list_basisTransvectionLinearEquiv_prod_mem_spin_range_of_two_lt_card
    {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (hcard : 2 < Fintype.card ι)
    (b : Module.Basis ι K W) (L : List (Matrix.TransvectionStruct ι K)) :
    (L.map (fun t =>
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (basisTransvectionLinearEquiv (K := K) (W := W) b t))).prod ∈
      MonoidHom.range
        (spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W)) := by sorry
