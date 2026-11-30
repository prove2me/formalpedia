-- Prove2me | Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
-- name    : Spinor.spinRepresentation_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:58:20.304115+00:00
-- url     : https://prove2.me/theorems/d4d56d4d-d0e5-5b17-9f4a-68562f75aa58
-- title:
--   Spinor: spin Representation apply
-- statement:
--   The Spinor construction uses the spin Representation apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/SpinRep.lean#L67-L68
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/SpinRep.lean#L67-L68

import Definitions.hex_6b.hex_50.Def_Spinor_CliffordAction
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]

theorem Spinor.spinRepresentation_apply (x : spinGroup Q) :
    spinRepresentation Q x = cliffordAction Q x := by sorry

attribute [defeq] Spinor.spinRepresentation_apply
