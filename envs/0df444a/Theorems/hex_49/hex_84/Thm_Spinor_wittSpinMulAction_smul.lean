-- Prove2me | Theorems.hex_49.hex_84.Thm_Spinor_wittSpinMulAction_smul
-- name    : Spinor.wittSpinMulAction_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:29:04.135514+00:00
-- url     : https://prove2.me/theorems/4984d970-1484-5d71-9c45-cb17babb2cc4
-- title:
--   Spinor: witt Spin Mul Action smul
-- statement:
--   The Spinor construction uses the witt Spin Mul Action smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1594-L1598
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1594-L1598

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

theorem Spinor.wittSpinMulAction_smul (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace))
    (g : spinGroup Q) (x : WittExteriorModel (K := K) Q) :
    letI := wittSpinMulAction (K := K) Q e
    g • x = wittSpinRepresentation (K := K) Q e g x := by sorry

attribute [defeq] Spinor.wittSpinMulAction_smul
