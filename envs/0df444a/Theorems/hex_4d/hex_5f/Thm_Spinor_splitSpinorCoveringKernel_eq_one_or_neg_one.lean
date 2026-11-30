-- Prove2me | Theorems.hex_4d.hex_5f.Thm_Spinor_splitSpinorCoveringKernel_eq_one_or_neg_one
-- name    : Spinor.splitSpinorCoveringKernel_eq_one_or_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:34:46.359926+00:00
-- url     : https://prove2.me/theorems/4d5f3fe0-d191-56fe-9b25-48b732e7856b
-- title:
--   Spinor: split Spinor Covering Kernel eq one or neg one
-- statement:
--   In split rank, the ambient spin-to-isometry kernel is exactly the scalar elements `±1`, stated
--   on the canonical chosen-model API.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2353-L2359
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2353-L2359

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

theorem Spinor.splitSpinorCoveringKernel_eq_one_or_neg_one (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex) (x : spinGroup Q) :
    spinIsometryRepresentation (Q := Q) x = 1 ↔
      (x : CliffordAlgebra Q) = 1 ∨ (x : CliffordAlgebra Q) = -1 := by sorry
