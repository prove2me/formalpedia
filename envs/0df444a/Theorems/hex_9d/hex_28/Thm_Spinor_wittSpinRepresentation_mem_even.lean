-- Prove2me | Theorems.hex_9d.hex_28.Thm_Spinor_wittSpinRepresentation_mem_even
-- name    : Spinor.wittSpinRepresentation_mem_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:33:17.639814+00:00
-- url     : https://prove2.me/theorems/9d28099e-00d6-58c0-86ea-2a6ed32f0fa0
-- title:
--   Spinor: witt Spin Representation mem even
-- statement:
--   The transported Witt-model spin action preserves the even half.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1784-L1790
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1784-L1790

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

theorem Spinor.wittSpinRepresentation_mem_even (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace))
    {g : spinGroup Q} {x : WittExteriorModel (K := K) Q}
    (hx : x ∈ evenWittExterior (K := K) Q) :
    wittSpinRepresentation (K := K) Q e g x ∈ evenWittExterior (K := K) Q := by sorry
