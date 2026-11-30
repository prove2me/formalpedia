-- Prove2me | Theorems.hex_86.hex_9c.Thm_QuadraticForm_IsTotallyIsotropic_mono
-- name    : QuadraticForm.IsTotallyIsotropic.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:55:49.694502+00:00
-- url     : https://prove2.me/theorems/869ce48c-3961-581b-870a-4113dfe21ee0
-- title:
--   Is Totally Isotropic: mono
-- statement:
--   The Is Totally Isotropic construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Isotropic.lean#L52-L56
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Isotropic.lean#L52-L56

import Definitions.hex_79.hex_8a.Def_Spinor_Notation
import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
set_option autoImplicit false
open QuadraticForm
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem QuadraticForm.IsTotallyIsotropic.mono {Q : QuadraticForm R M} {W U : Submodule R M}
    (hU : Q.IsTotallyIsotropic U) (hWU : W ≤ U) :
    Q.IsTotallyIsotropic W := by sorry
