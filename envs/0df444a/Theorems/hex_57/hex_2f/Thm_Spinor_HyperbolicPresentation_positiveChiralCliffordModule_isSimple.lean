-- Prove2me | Theorems.hex_57.hex_2f.Thm_Spinor_HyperbolicPresentation_positiveChiralCliffordModule_isSimple
-- name    : Spinor.HyperbolicPresentation.positiveChiralCliffordModule_isSimple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:30:48.150737+00:00
-- url     : https://prove2.me/theorems/572f5174-1429-5058-81cc-cc1f04ce7bce
-- title:
--   Hyperbolic Presentation: positive Chiral Clifford Module is Simple
-- statement:
--   The positive-chiral half of the presented chosen model is simple under the even Clifford
--   action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L774-L781
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L774-L781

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
variable [FiniteDimensional K V]

theorem Spinor.HyperbolicPresentation.positiveChiralCliffordModule_isSimple (P : HyperbolicPresentation Q) :
    letI := P.positiveChiralCliffordModule
    IsSimpleModule (CliffordAlgebra.even Q) P.positiveChiralSpinorModule := by sorry
