-- Prove2me | Theorems.hex_78.hex_4f.Thm_Spinor_positiveWittCliffordModule_smul
-- name    : Spinor.positiveWittCliffordModule_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:29:01.293199+00:00
-- url     : https://prove2.me/theorems/784f0d89-9302-55b3-8840-c02af9a1046d
-- title:
--   Spinor: positive Witt Clifford Module smul
-- statement:
--   The Spinor construction uses the positive Witt Clifford Module smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1571-L1577
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1571-L1577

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

theorem Spinor.positiveWittCliffordModule_smul (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace))
    (a : CliffordAlgebra.even Q) (x : positiveWittExterior (K := K) Q) :
    letI := positiveWittCliffordModule (K := K) Q e
    a • x = positiveWittCliffordAction (K := K) Q e a x := by sorry
