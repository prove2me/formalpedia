-- Prove2me | Theorems.hex_7e.hex_19.Thm_Spinor_spinRepresentation_mem_negativeChiral
-- name    : Spinor.spinRepresentation_mem_negativeChiral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:20:23.325081+00:00
-- url     : https://prove2.me/theorems/7e191da6-ca33-5727-8f31-be79ff386bae
-- title:
--   Spinor: spin Representation mem negative Chiral
-- statement:
--   The Spinor construction uses the spin Representation mem negative Chiral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Chiral.lean#L355-L359
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Chiral.lean#L355-L359

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]

theorem Spinor.spinRepresentation_mem_negativeChiral {x : spinGroup Q}
    {v : SpinorModule (R := R) (M := M) Q}
    (hv : v ∈ negativeChiral (R := R) (M := M) Q) :
    spinRepresentation Q x v ∈ negativeChiral (R := R) (M := M) Q := by sorry
