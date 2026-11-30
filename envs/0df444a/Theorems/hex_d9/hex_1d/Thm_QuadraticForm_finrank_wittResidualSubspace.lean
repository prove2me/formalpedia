-- Prove2me | Theorems.hex_d9.hex_1d.Thm_QuadraticForm_finrank_wittResidualSubspace
-- name    : QuadraticForm.finrank_wittResidualSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:57:14.657524+00:00
-- url     : https://prove2.me/theorems/d91d91ed-422e-5ede-ae77-507ff0dff1d1
-- title:
--   Quadratic Form: finrank witt Residual Subspace
-- statement:
--   The canonical residual factor has dimension `dim(V) - 2 * wittIndex`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/WittDecomp.lean#L1072-L1077
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/WittDecomp.lean#L1072-L1077

import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
import Definitions.hex_2d.hex_ba.Def_Spinor_WittDecomp
set_option autoImplicit false
open QuadraticForm
open Classical
set_option linter.unusedSectionVars false
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W U : Submodule K V}

theorem QuadraticForm.finrank_wittResidualSubspace (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    Module.finrank K Q.wittResidualSubspace = Module.finrank K V - 2 * Q.wittIndex := by sorry
