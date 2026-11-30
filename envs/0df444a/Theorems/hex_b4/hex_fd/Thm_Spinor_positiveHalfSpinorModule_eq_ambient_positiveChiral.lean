-- Prove2me | Theorems.hex_b4.hex_fd.Thm_Spinor_positiveHalfSpinorModule_eq_ambient_positiveChiral
-- name    : Spinor.positiveHalfSpinorModule_eq_ambient_positiveChiral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:31:56.803948+00:00
-- url     : https://prove2.me/theorems/b4fd50c1-fdb8-5faf-acc5-956676952c66
-- title:
--   Spinor: positive Half Spinor Module eq ambient positive Chiral
-- statement:
--   The canonical chosen-model positive half-spin module `S⁺ = positiveHalfSpinorModule Q` is,
--   definitionally, the ambient `positiveChiral` submodule of the zero-form exterior-algebra spinor
--   module on `Q.wittSubspace`. This is the split-rank identification of the chosen even summand with
--   the ambient chiral module `S⁺` (see `ROADMAP.md` §3.2).
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2649-L2652
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2649-L2652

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

theorem Spinor.positiveHalfSpinorModule_eq_ambient_positiveChiral (Q : QuadraticForm K V) :
    positiveHalfSpinorModule (K := K) Q =
      positiveChiral (R := K) (M := Q.wittSubspace) (0 : QuadraticForm K Q.wittSubspace) := by sorry
