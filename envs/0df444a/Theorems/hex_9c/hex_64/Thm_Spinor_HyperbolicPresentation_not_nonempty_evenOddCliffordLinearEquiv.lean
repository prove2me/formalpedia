-- Prove2me | Theorems.hex_9c.hex_64.Thm_Spinor_HyperbolicPresentation_not_nonempty_evenOddCliffordLinearEquiv
-- name    : Spinor.HyperbolicPresentation.not_nonempty_evenOddCliffordLinearEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:30:36.371344+00:00
-- url     : https://prove2.me/theorems/9c6452e4-6ec0-5689-bf7c-0237c5367eae
-- title:
--   Hyperbolic Presentation: not nonempty even Odd Clifford Linear Equiv
-- statement:
--   The chosen even and odd halves attached to an explicit hyperbolic presentation are inequivalent
--   as modules over the even Clifford algebra.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L630-L636
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L630-L636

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

theorem Spinor.HyperbolicPresentation.not_nonempty_evenOddCliffordLinearEquiv [FiniteDimensional K V]
    (P : HyperbolicPresentation Q) :
    letI := P.evenCliffordModule
    letI := P.oddCliffordModule
    ¬ Nonempty (P.evenSpinorModule ≃ₗ[CliffordAlgebra.even Q] P.oddSpinorModule) := by sorry
