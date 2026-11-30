-- Prove2me | Theorems.hex_cb.hex_b6.Thm_Spinor_not_nonempty_positiveNegativeWittCliffordLinearEquiv
-- name    : Spinor.not_nonempty_positiveNegativeWittCliffordLinearEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:33:01.185366+00:00
-- url     : https://prove2.me/theorems/cbb6da8f-73ef-5c53-a688-8758933d19f2
-- title:
--   Spinor: not nonempty positive Negative Witt Clifford Linear Equiv
-- statement:
--   The positive- and negative-chiral halves of the canonical Witt model are inequivalent under
--   the even Clifford action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1774-L1781
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1774-L1781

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

theorem Spinor.not_nonempty_positiveNegativeWittCliffordLinearEquiv (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    letI := positiveWittCliffordModule (K := K) Q e
    letI := negativeWittCliffordModule (K := K) Q e
    ¬ Nonempty
      (positiveWittExterior (K := K) Q ≃ₗ[CliffordAlgebra.even Q] negativeWittExterior (K := K) Q) := by sorry
