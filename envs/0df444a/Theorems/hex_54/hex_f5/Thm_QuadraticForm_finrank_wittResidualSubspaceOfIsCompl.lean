-- Prove2me | Theorems.hex_54.hex_f5.Thm_QuadraticForm_finrank_wittResidualSubspaceOfIsCompl
-- name    : QuadraticForm.finrank_wittResidualSubspaceOfIsCompl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:57:14.873385+00:00
-- url     : https://prove2.me/theorems/54f586eb-3fac-5f56-93a0-2645037e3b30
-- title:
--   Quadratic Form: finrank witt Residual Subspace Of Is Compl
-- statement:
--   The residual factor has the expected codimension inside the chosen complement.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/WittDecomp.lean#L304-L319
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/WittDecomp.lean#L304-L319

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

theorem QuadraticForm.finrank_wittResidualSubspaceOfIsCompl
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W) (hWU : IsCompl W U) :
    Module.finrank K (wittResidualSubspaceOfIsCompl (K := K) Q W U) =
      Module.finrank K V - 2 * Module.finrank K W := by sorry
