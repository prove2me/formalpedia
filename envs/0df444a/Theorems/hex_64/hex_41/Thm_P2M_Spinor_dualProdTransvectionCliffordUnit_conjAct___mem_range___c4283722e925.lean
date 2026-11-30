-- Prove2me | Theorems.hex_64.hex_41.Thm_P2M_Spinor_dualProdTransvectionCliffordUnit_conjAct___mem_range___c4283722e925
-- name    : P2M_Spinor_dualProdTransvectionCliffordUnit_conjAct___mem_range___c4283722e925
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:03:58.429987+00:00
-- url     : https://prove2.me/theorems/64419996-60dc-573d-8b55-24b3b442bdf1
-- title:
--   P2 M Spinor dual Prod Transvection Clifford Unit conj Act   mem range   c4283722e925: P2 M Spinor dual Prod Transvection Clifford Unit conj Act   mem range   c4283722e925
-- statement:
--   In particular, the explicit transvection unit sends each Clifford vector back into the vector
--   copy `ι(Q)(W* × W)`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2200-L2208
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2200-L2208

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
omit [Invertible (2 : K)]

theorem P2M_Spinor_dualProdTransvectionCliffordUnit_conjAct___mem_range___c4283722e925
    (δ : Module.Dual K W) (w : W) (hδ : δ w = 0)
    (d : Module.Dual K W) (u : W) :
    ConjAct.toConjAct
        (dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ) •
          CliffordAlgebra.ι (QuadraticForm.dualProd K W) (d, u) ∈
        LinearMap.range (CliffordAlgebra.ι (QuadraticForm.dualProd K W)) := by sorry

alias «Spinor».«dualProdTransvectionCliffordUnit_conjAct_ι_mem_range_ι» := P2M_Spinor_dualProdTransvectionCliffordUnit_conjAct___mem_range___c4283722e925
