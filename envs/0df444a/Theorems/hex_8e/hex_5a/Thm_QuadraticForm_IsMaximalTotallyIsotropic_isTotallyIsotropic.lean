-- Prove2me | Theorems.hex_8e.hex_5a.Thm_QuadraticForm_IsMaximalTotallyIsotropic_isTotallyIsotropic
-- name    : QuadraticForm.IsMaximalTotallyIsotropic.isTotallyIsotropic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:55:34.254172+00:00
-- url     : https://prove2.me/theorems/8e5a231f-8aec-5aa7-b662-ccfab37455b6
-- title:
--   Is Maximal Totally Isotropic: is Totally Isotropic
-- statement:
--   The Is Maximal Totally Isotropic construction uses the is Totally Isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Isotropic.lean#L90-L93
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Isotropic.lean#L90-L93

import Definitions.hex_79.hex_8a.Def_Spinor_Notation
import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
set_option autoImplicit false
open QuadraticForm
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem QuadraticForm.IsMaximalTotallyIsotropic.isTotallyIsotropic {Q : QuadraticForm R M} {W : Submodule R M}
    (hW : Q.IsMaximalTotallyIsotropic W) :
    Q.IsTotallyIsotropic W := by sorry
