-- Prove2me | Theorems.hex_ce.hex_d2.Thm_Spinor_HyperbolicPresentation_cliffordModule_isSimple
-- name    : Spinor.HyperbolicPresentation.cliffordModule_isSimple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:30:43.960341+00:00
-- url     : https://prove2.me/theorems/ced2d1a9-a4be-57f2-8ec6-945340cbaccb
-- title:
--   Hyperbolic Presentation: clifford Module is Simple
-- statement:
--   The chosen-model Clifford module attached to an explicit hyperbolic presentation is simple.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L536-L539
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L536-L539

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

theorem Spinor.HyperbolicPresentation.cliffordModule_isSimple [FiniteDimensional K V] (P : HyperbolicPresentation Q) :
    letI := P.cliffordModule
    IsSimpleModule (CliffordAlgebra Q) P.spinorModule := by sorry
