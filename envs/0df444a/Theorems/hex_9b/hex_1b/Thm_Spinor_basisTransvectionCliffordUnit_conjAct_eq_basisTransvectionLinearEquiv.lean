-- Prove2me | Theorems.hex_9b.hex_1b.Thm_Spinor_basisTransvectionCliffordUnit_conjAct_eq_basisTransvectionLinearEquiv
-- name    : Spinor.basisTransvectionCliffordUnit_conjAct_eq_basisTransvectionLinearEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:02:09.073377+00:00
-- url     : https://prove2.me/theorems/9b1b556e-4bd5-598a-9f51-f9c2bce0f4de
-- title:
--   Spinor: basis Transvection Clifford Unit conj Act eq basis Transvection Linear Equiv
-- statement:
--   The Spinor construction uses the basis Transvection Clifford Unit conj Act eq basis Transvection Linear Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2679-L2690
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2679-L2690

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

theorem Spinor.basisTransvectionCliffordUnit_conjAct_eq_basisTransvectionLinearEquiv
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K)
    (d : Module.Dual K W) (u : W) :
    ConjAct.toConjAct (basisTransvectionCliffordUnit (K := K) (W := W) b t) •
        CliffordAlgebra.ι (QuadraticForm.dualProd K W) (d, u) =
      CliffordAlgebra.ι (QuadraticForm.dualProd K W)
        (((dualProdSpecialOrthogonalOfLinearEquiv (K := K)
            (basisTransvectionLinearEquiv (K := K) (W := W) b t)).1) (d, u)) := by sorry
