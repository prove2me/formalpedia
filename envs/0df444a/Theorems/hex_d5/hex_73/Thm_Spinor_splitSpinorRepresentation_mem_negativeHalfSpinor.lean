-- Prove2me | Theorems.hex_d5.hex_73.Thm_Spinor_splitSpinorRepresentation_mem_negativeHalfSpinor
-- name    : Spinor.splitSpinorRepresentation_mem_negativeHalfSpinor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:35:15.365805+00:00
-- url     : https://prove2.me/theorems/d5734162-cac0-5b1c-9583-8b1b9dea3d6b
-- title:
--   Spinor: split Spinor Representation mem negative Half Spinor
-- statement:
--   The split-rank spin action preserves the canonical negative half-spin module.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2570-L2576
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2570-L2576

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

theorem Spinor.splitSpinorRepresentation_mem_negativeHalfSpinor (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    {g : spinGroup Q} {x : splitSpinorModule (K := K) Q}
    (hx : x ∈ negativeHalfSpinorModule (K := K) Q) :
    splitSpinorRepresentation (K := K) Q hQ hsplit g x ∈ negativeHalfSpinorModule (K := K) Q := by sorry
