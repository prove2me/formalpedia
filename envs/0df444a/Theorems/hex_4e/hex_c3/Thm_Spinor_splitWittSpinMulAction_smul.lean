-- Prove2me | Theorems.hex_4e.hex_c3.Thm_Spinor_splitWittSpinMulAction_smul
-- name    : Spinor.splitWittSpinMulAction_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:29:42.915727+00:00
-- url     : https://prove2.me/theorems/4ec35386-b75a-5c98-a167-c8bdfce2e83f
-- title:
--   Spinor: split Witt Spin Mul Action smul
-- statement:
--   The Spinor construction uses the split Witt Spin Mul Action smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1922-L1926
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1922-L1926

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

theorem Spinor.splitWittSpinMulAction_smul (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (g : spinGroup Q) (x : WittExteriorModel (K := K) Q) :
    letI := splitWittSpinMulAction (K := K) Q hQ hsplit
    g • x = splitWittSpinRepresentation (K := K) Q hQ hsplit g x := by sorry

attribute [defeq] Spinor.splitWittSpinMulAction_smul
