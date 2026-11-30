-- Prove2me | Theorems.hex_50.hex_c0.Thm_Spinor_oddSplitCliffordAction_isSimpleModule
-- name    : Spinor.oddSplitCliffordAction_isSimpleModule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:18:03.227218+00:00
-- url     : https://prove2.me/theorems/50c0a304-a402-52d1-9a52-beafadaa6884
-- title:
--   Spinor: odd Split Clifford Action is Simple Module
-- statement:
--   For positive split rank, the chosen odd half of `⋀W` is simple under the even split Clifford
--   action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L1825-L1928
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L1825-L1928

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

theorem Spinor.oddSplitCliffordAction_isSimpleModule (W : Submodule K V)
    (hW : 0 < Module.finrank K W) :
    letI := oddSplitCliffordModule (K := K) W
    IsSimpleModule (CliffordAlgebra.even (QuadraticForm.dualProd K W))
      (oddExteriorSubmodule (K := K) W) := by sorry
