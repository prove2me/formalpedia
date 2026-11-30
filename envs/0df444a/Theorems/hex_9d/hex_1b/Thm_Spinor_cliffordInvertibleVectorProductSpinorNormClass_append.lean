-- Prove2me | Theorems.hex_9d.hex_1b.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_append
-- name    : Spinor.cliffordInvertibleVectorProductSpinorNormClass_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:55:15.31511+00:00
-- url     : https://prove2.me/theorems/9d1b8d8e-4e9f-5b1c-a8c2-231372ed0ce2
-- title:
--   Spinor: clifford Invertible Vector Product Spinor Norm Class append
-- statement:
--   The Spinor construction uses the clifford Invertible Vector Product Spinor Norm Class append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L248-L253
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L248-L253

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordInvertibleVectorProductSpinorNormClass_append (Q : QuadraticForm R M)
    (l₁ l₂ : List (InvertibleQuadraticVector Q)) :
    cliffordInvertibleVectorProductSpinorNormClass Q (l₁ ++ l₂) =
      cliffordInvertibleVectorProductSpinorNormClass Q l₁ *
        cliffordInvertibleVectorProductSpinorNormClass Q l₂ := by sorry
