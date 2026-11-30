-- Prove2me | Theorems.hex_82.hex_5c.Thm_Spinor_HyperbolicPresentation_oddCliffordModule_isSimple
-- name    : Spinor.HyperbolicPresentation.oddCliffordModule_isSimple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:30:33.627023+00:00
-- url     : https://prove2.me/theorems/825cdfb7-4c3f-5ad7-b6b2-01212e5993f5
-- title:
--   Hyperbolic Presentation: odd Clifford Module is Simple
-- statement:
--   For positive split rank, the chosen odd half attached to an explicit hyperbolic presentation is
--   simple under the even Clifford action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L621-L626
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L621-L626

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

theorem Spinor.HyperbolicPresentation.oddCliffordModule_isSimple [FiniteDimensional K V] (P : HyperbolicPresentation Q)
    (hW : 0 < Module.finrank K P.W) :
    letI := P.oddCliffordModule
    IsSimpleModule (CliffordAlgebra.even Q) P.oddSpinorModule := by sorry
