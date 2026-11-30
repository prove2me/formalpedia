-- Prove2me | Theorems.hex_71.hex_56.Thm_Spinor_HyperbolicPresentation_evenCliffordModule_isSimple
-- name    : Spinor.HyperbolicPresentation.evenCliffordModule_isSimple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:30:30.773285+00:00
-- url     : https://prove2.me/theorems/715635d7-cc4d-5554-88ad-c43c0885e5a8
-- title:
--   Hyperbolic Presentation: even Clifford Module is Simple
-- statement:
--   The chosen even half attached to an explicit hyperbolic presentation is simple under the even
--   Clifford action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L613-L617
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L613-L617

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
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]

theorem Spinor.HyperbolicPresentation.evenCliffordModule_isSimple [FiniteDimensional K V] (P : HyperbolicPresentation Q) :
    letI := P.evenCliffordModule
    IsSimpleModule (CliffordAlgebra.even Q) P.evenSpinorModule := by sorry
