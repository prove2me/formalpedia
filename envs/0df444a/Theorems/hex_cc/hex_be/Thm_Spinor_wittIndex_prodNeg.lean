-- Prove2me | Theorems.hex_cc.hex_be.Thm_Spinor_wittIndex_prodNeg
-- name    : Spinor.wittIndex_prodNeg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:32:58.784602+00:00
-- url     : https://prove2.me/theorems/ccbec321-d762-50dd-a33e-899e8f3b1603
-- title:
--   Spinor: witt Index prod Neg
-- statement:
--   The doubled form `Q ⊕ (-Q)` has Witt index `dim(V)`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ProdNeg.lean#L303-L308
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ProdNeg.lean#L303-L308

import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] [Invertible (2 : K)]

theorem Spinor.wittIndex_prodNeg (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    QuadraticForm.wittIndex (((Q.prod <| -Q) : QuadraticForm K (V × V))) = Module.finrank K V := by sorry
