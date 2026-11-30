-- Prove2me | Theorems.hex_81.hex_14.Thm_Spinor_evenSplitWittCliffordModule_smul
-- name    : Spinor.evenSplitWittCliffordModule_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:29:49.19345+00:00
-- url     : https://prove2.me/theorems/81142427-f649-5304-8f93-8e63e558d40f
-- title:
--   Spinor: even Split Witt Clifford Module smul
-- statement:
--   The Spinor construction uses the even Split Witt Clifford Module smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2009-L2013
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2009-L2013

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

theorem Spinor.evenSplitWittCliffordModule_smul (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (a : CliffordAlgebra.even Q) (x : evenWittExterior (K := K) Q) :
    letI := evenSplitWittCliffordModule (K := K) Q hQ hsplit
    a • x = evenSplitWittCliffordAction (K := K) Q hQ hsplit a x := by sorry

attribute [defeq] Spinor.evenSplitWittCliffordModule_smul
