-- Prove2me | Theorems.hex_c1.hex_fc.Thm_Spinor_dualProdSpecialOrthogonalOf_list_basisTransvectionLinearEquiv_prod_mem_spin_range
-- name    : Spinor.dualProdSpecialOrthogonalOf_list_basisTransvectionLinearEquiv_prod_mem_spin_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:02:59.023296+00:00
-- url     : https://prove2.me/theorems/c1fcf586-6187-5cc9-be33-0ae019d6639c
-- title:
--   Spinor: dual Prod Special Orthogonal Of list basis Transvection Linear Equiv prod mem spin range
-- statement:
--   Products of basis transvections lie in the spin image.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L4957-L4975
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L4957-L4975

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

theorem Spinor.dualProdSpecialOrthogonalOf_list_basisTransvectionLinearEquiv_prod_mem_spin_range
    {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (L : List (Matrix.TransvectionStruct ι K)) :
    (L.map (fun t =>
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (basisTransvectionLinearEquiv (K := K) (W := W) b t))).prod ∈
      MonoidHom.range
        (spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W)) := by sorry
