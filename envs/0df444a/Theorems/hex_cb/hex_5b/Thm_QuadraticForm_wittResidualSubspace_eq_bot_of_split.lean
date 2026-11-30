-- Prove2me | Theorems.hex_cb.hex_5b.Thm_QuadraticForm_wittResidualSubspace_eq_bot_of_split
-- name    : QuadraticForm.wittResidualSubspace_eq_bot_of_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:57:17.107593+00:00
-- url     : https://prove2.me/theorems/cb5b72ff-1635-58a0-88cd-c4dbd824fdce
-- title:
--   Quadratic Form: witt Residual Subspace eq bot of split
-- statement:
--   In split rank, the canonical residual factor vanishes.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/WittDecomp.lean#L1099-L1104
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/WittDecomp.lean#L1099-L1104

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

theorem QuadraticForm.wittResidualSubspace_eq_bot_of_split (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    Q.wittResidualSubspace = ⊥ := by sorry
