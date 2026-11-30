-- Prove2me | Theorems.hex_4d.hex_a8.Thm_Spinor_negativeWittCliffordModule_smul
-- name    : Spinor.negativeWittCliffordModule_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:29:04.517871+00:00
-- url     : https://prove2.me/theorems/4da8fc8f-2387-556f-be81-28a854fbf0b8
-- title:
--   Spinor: negative Witt Clifford Module smul
-- statement:
--   The Spinor construction uses the negative Witt Clifford Module smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1579-L1585
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1579-L1585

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

theorem Spinor.negativeWittCliffordModule_smul (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace))
    (a : CliffordAlgebra.even Q) (x : negativeWittExterior (K := K) Q) :
    letI := negativeWittCliffordModule (K := K) Q e
    a • x = negativeWittCliffordAction (K := K) Q e a x := by sorry
