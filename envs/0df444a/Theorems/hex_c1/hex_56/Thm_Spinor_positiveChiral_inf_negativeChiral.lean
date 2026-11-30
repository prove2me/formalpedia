-- Prove2me | Theorems.hex_c1.hex_56.Thm_Spinor_positiveChiral_inf_negativeChiral
-- name    : Spinor.positiveChiral_inf_negativeChiral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:19:47.369144+00:00
-- url     : https://prove2.me/theorems/c156ceb6-85f5-501c-ba64-391323c75497
-- title:
--   Spinor: positive Chiral inf negative Chiral
-- statement:
--   The Spinor construction uses the positive Chiral inf negative Chiral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Chiral.lean#L107-L109
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Chiral.lean#L107-L109

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]

theorem Spinor.positiveChiral_inf_negativeChiral :
    positiveChiral (R := R) (M := M) Q ⊓ negativeChiral (R := R) (M := M) Q = ⊥ := by sorry
