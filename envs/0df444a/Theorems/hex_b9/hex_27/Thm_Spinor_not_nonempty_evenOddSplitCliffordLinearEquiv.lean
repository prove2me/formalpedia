-- Prove2me | Theorems.hex_b9.hex_27.Thm_Spinor_not_nonempty_evenOddSplitCliffordLinearEquiv
-- name    : Spinor.not_nonempty_evenOddSplitCliffordLinearEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:18:06.493995+00:00
-- url     : https://prove2.me/theorems/b927a420-f8fe-5079-b2df-6c8176a178a6
-- title:
--   Spinor: not nonempty even Odd Split Clifford Linear Equiv
-- statement:
--   The chosen even and odd halves of `⋀W` are inequivalent as modules over the even split Clifford
--   algebra.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L2080-L2112
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L2080-L2112

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable [FiniteDimensional K V]

theorem Spinor.not_nonempty_evenOddSplitCliffordLinearEquiv (W : Submodule K V) :
    letI := evenSplitCliffordModule (K := K) W
    letI := oddSplitCliffordModule (K := K) W
    ¬ Nonempty
      (evenExteriorSubmodule (K := K) W ≃ₗ[CliffordAlgebra.even (QuadraticForm.dualProd K W)]
        oddExteriorSubmodule (K := K) W) := by sorry
