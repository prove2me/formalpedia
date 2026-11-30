-- Prove2me | Theorems.hex_d5.hex_df.Thm_Spinor_splitWittCliffordModule_smul
-- name    : Spinor.splitWittCliffordModule_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:29:13.244151+00:00
-- url     : https://prove2.me/theorems/d5df9c33-b497-5ec7-9321-11cb04456ae4
-- title:
--   Spinor: split Witt Clifford Module smul
-- statement:
--   The Spinor construction uses the split Witt Clifford Module smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1900-L1904
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1900-L1904

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]

theorem Spinor.splitWittCliffordModule_smul (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (a : CliffordAlgebra Q) (x : WittExteriorModel (K := K) Q) :
    letI := splitWittCliffordModule (K := K) Q hQ hsplit
    a • x = splitWittCliffordAction (K := K) Q hQ hsplit a x := by sorry

attribute [defeq] Spinor.splitWittCliffordModule_smul
