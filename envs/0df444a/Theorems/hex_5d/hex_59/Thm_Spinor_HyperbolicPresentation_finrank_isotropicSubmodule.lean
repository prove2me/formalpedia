-- Prove2me | Theorems.hex_5d.hex_59.Thm_Spinor_HyperbolicPresentation_finrank_isotropicSubmodule
-- name    : Spinor.HyperbolicPresentation.finrank_isotropicSubmodule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:32:02.293918+00:00
-- url     : https://prove2.me/theorems/5d5925d5-cd3a-5403-a83b-0b7207ba7f88
-- title:
--   Hyperbolic Presentation: finrank isotropic Submodule
-- statement:
--   The transported isotropic subspace has the expected dimension `dim W`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L153-L155
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L153-L155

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

theorem Spinor.HyperbolicPresentation.finrank_isotropicSubmodule (P : HyperbolicPresentation Q) :
    Module.finrank K (P.isotropicSubmodule) = Module.finrank K P.W := by sorry
