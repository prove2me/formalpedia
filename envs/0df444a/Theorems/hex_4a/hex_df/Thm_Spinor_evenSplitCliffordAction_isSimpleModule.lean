-- Prove2me | Theorems.hex_4a.hex_df.Thm_Spinor_evenSplitCliffordAction_isSimpleModule
-- name    : Spinor.evenSplitCliffordAction_isSimpleModule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:17:59.222457+00:00
-- url     : https://prove2.me/theorems/4adf9f88-1409-511f-86a4-8052ec6ed672
-- title:
--   Spinor: even Split Clifford Action is Simple Module
-- statement:
--   The chosen even half of `⋀W` is simple under the even split Clifford action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L1730-L1821
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L1730-L1821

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

theorem Spinor.evenSplitCliffordAction_isSimpleModule (W : Submodule K V) :
    letI := evenSplitCliffordModule (K := K) W
    IsSimpleModule (CliffordAlgebra.even (QuadraticForm.dualProd K W))
      (evenExteriorSubmodule (K := K) W) := by sorry
