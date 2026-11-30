-- Prove2me | Theorems.hex_6b.hex_ac.Thm_Spinor_wittSpinRepresentation_mem_positiveChiral
-- name    : Spinor.wittSpinRepresentation_mem_positiveChiral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:33:32.842211+00:00
-- url     : https://prove2.me/theorems/6bacbd85-e2b8-5a02-8f3e-e2a44e99abe3
-- title:
--   Spinor: witt Spin Representation mem positive Chiral
-- statement:
--   The transported Witt-model spin action preserves the positive-chiral half.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1818-L1824
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1818-L1824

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

theorem Spinor.wittSpinRepresentation_mem_positiveChiral (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace))
    {g : spinGroup Q} {x : WittExteriorModel (K := K) Q}
    (hx : x ∈ positiveWittExterior (K := K) Q) :
    wittSpinRepresentation (K := K) Q e g x ∈ positiveWittExterior (K := K) Q := by sorry
