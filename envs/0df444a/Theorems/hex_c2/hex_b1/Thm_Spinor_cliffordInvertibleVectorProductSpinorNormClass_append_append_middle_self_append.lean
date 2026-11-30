-- Prove2me | Theorems.hex_c2.hex_b1.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_append_append_middle_self_append
-- name    : Spinor.cliffordInvertibleVectorProductSpinorNormClass_append_append_middle_self_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:55:46.681162+00:00
-- url     : https://prove2.me/theorems/c2b13360-8b21-5870-9bac-31a46a5d4c38
-- title:
--   Spinor: clifford Invertible Vector Product Spinor Norm Class append append middle self append
-- statement:
--   The Spinor construction uses the clifford Invertible Vector Product Spinor Norm Class append append middle self append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L355-L373
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L355-L373

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordInvertibleVectorProductSpinorNormClass_append_append_middle_self_append
    (Q : QuadraticForm R M)
    (l₁ l l₂ l₃ : List (InvertibleQuadraticVector Q)) :
    cliffordInvertibleVectorProductSpinorNormClass Q (l₁ ++ l ++ l₂ ++ l ++ l₃) =
      cliffordInvertibleVectorProductSpinorNormClass Q (l₁ ++ l₂ ++ l₃) := by sorry
