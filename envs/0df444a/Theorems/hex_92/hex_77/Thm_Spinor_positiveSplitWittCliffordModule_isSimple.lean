-- Prove2me | Theorems.hex_92.hex_77.Thm_Spinor_positiveSplitWittCliffordModule_isSimple
-- name    : Spinor.positiveSplitWittCliffordModule_isSimple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:31:43.011788+00:00
-- url     : https://prove2.me/theorems/927762da-5456-5e27-8ae7-aa4ff55d386e
-- title:
--   Spinor: positive Split Witt Clifford Module is Simple
-- statement:
--   The split-rank positive-chiral half of the canonical Witt model is simple under the even
--   Clifford action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2122-L2127
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2122-L2127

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

theorem Spinor.positiveSplitWittCliffordModule_isSimple (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    letI := positiveSplitWittCliffordModule (K := K) Q hQ hsplit
    IsSimpleModule (CliffordAlgebra.even Q) (positiveWittExterior (K := K) Q) := by sorry
