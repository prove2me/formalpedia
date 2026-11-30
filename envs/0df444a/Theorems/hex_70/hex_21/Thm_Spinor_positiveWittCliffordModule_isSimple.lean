-- Prove2me | Theorems.hex_70.hex_21.Thm_Spinor_positiveWittCliffordModule_isSimple
-- name    : Spinor.positiveWittCliffordModule_isSimple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:33:00.482773+00:00
-- url     : https://prove2.me/theorems/7021428f-9df6-523b-a222-bc885c760608
-- title:
--   Spinor: positive Witt Clifford Module is Simple
-- statement:
--   The positive-chiral half of the canonical Witt model is simple under the even Clifford
--   action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1755-L1760
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1755-L1760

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

theorem Spinor.positiveWittCliffordModule_isSimple (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    letI := positiveWittCliffordModule (K := K) Q e
    IsSimpleModule (CliffordAlgebra.even Q) (positiveWittExterior (K := K) Q) := by sorry
