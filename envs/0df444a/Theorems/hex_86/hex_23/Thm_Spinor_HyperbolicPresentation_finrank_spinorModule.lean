-- Prove2me | Theorems.hex_86.hex_23.Thm_Spinor_HyperbolicPresentation_finrank_spinorModule
-- name    : Spinor.HyperbolicPresentation.finrank_spinorModule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:32:10.147619+00:00
-- url     : https://prove2.me/theorems/8623c482-e798-509c-9e16-d0adfde7086f
-- title:
--   Hyperbolic Presentation: finrank spinor Module
-- statement:
--   The chosen `⋀W` model attached to an explicit hyperbolic presentation has the expected size.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L162-L164
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L162-L164

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_59.hex_75.Thm_Spinor_finrank_spinorModule

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [FiniteDimensional K V]

theorem Spinor.HyperbolicPresentation.finrank_spinorModule (P : HyperbolicPresentation Q) :
    Module.finrank K (P.spinorModule) = 2 ^ (Module.finrank K V / 2) := by sorry
