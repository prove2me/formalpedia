-- Prove2me | Theorems.hex_94.hex_d4.Thm_Spinor_HyperbolicPresentation_exists_quadratic_eq_neg_one
-- name    : Spinor.HyperbolicPresentation.exists_quadratic_eq_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:30:16.196372+00:00
-- url     : https://prove2.me/theorems/94d4bc34-1b96-5630-be1a-497d71319ac4
-- title:
--   Hyperbolic Presentation: exists quadratic eq neg one
-- statement:
--   Positive hyperbolic rank forces the quadratic form to represent `-1`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L459-L469
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L459-L469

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
omit [Invertible (2 : K)]

theorem Spinor.HyperbolicPresentation.exists_quadratic_eq_neg_one [FiniteDimensional K V]
    (P : HyperbolicPresentation Q) (hW : 0 < Module.finrank K P.W) :
    ∃ v : V, Q v = -1 := by sorry
