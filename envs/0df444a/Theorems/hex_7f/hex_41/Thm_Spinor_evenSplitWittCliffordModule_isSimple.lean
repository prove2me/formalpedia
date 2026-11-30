-- Prove2me | Theorems.hex_7f.hex_41.Thm_Spinor_evenSplitWittCliffordModule_isSimple
-- name    : Spinor.evenSplitWittCliffordModule_isSimple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:34:02.129244+00:00
-- url     : https://prove2.me/theorems/7f4117c8-b939-5e0e-a376-adf9f623bf77
-- title:
--   Spinor: even Split Witt Clifford Module is Simple
-- statement:
--   The split-rank even half of the canonical Witt model is simple under the even Clifford
--   action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2092-L2097
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2092-L2097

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

theorem Spinor.evenSplitWittCliffordModule_isSimple (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    letI := evenSplitWittCliffordModule (K := K) Q hQ hsplit
    IsSimpleModule (CliffordAlgebra.even Q) (evenWittExterior (K := K) Q) := by sorry
