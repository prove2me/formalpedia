-- Prove2me | Theorems.hex_97.hex_7b.Thm_Spinor_not_nonempty_positiveNegativeSplitWittCliffordLinearEquiv
-- name    : Spinor.not_nonempty_positiveNegativeSplitWittCliffordLinearEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:31:47.018284+00:00
-- url     : https://prove2.me/theorems/977b9c01-dac4-503f-8ec2-d2f629de66a1
-- title:
--   Spinor: not nonempty positive Negative Split Witt Clifford Linear Equiv
-- statement:
--   In split rank, the positive- and negative-chiral halves of the canonical Witt model are
--   inequivalent under the even Clifford action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2141-L2148
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2141-L2148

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

theorem Spinor.not_nonempty_positiveNegativeSplitWittCliffordLinearEquiv (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    letI := positiveSplitWittCliffordModule (K := K) Q hQ hsplit
    letI := negativeSplitWittCliffordModule (K := K) Q hQ hsplit
    ¬ Nonempty
      (positiveWittExterior (K := K) Q ≃ₗ[CliffordAlgebra.even Q] negativeWittExterior (K := K) Q) := by sorry
