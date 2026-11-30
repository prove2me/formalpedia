-- Prove2me | Theorems.hex_77.hex_52.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_eq_of_perm_append_append_middle_self_append
-- name    : Spinor.cliffordInvertibleVectorProductSpinorNormClass_eq_of_perm_append_append_middle_self_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:56:01.298411+00:00
-- url     : https://prove2.me/theorems/7752c910-cb1c-54fd-90c2-0b6c7e98ac23
-- title:
--   Spinor: clifford Invertible Vector Product Spinor Norm Class eq of perm append append middle self append
-- statement:
--   The Spinor construction uses the clifford Invertible Vector Product Spinor Norm Class eq of perm append append middle self append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L388-L401
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L388-L401

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordInvertibleVectorProductSpinorNormClass_eq_of_perm_append_append_middle_self_append
    (Q : QuadraticForm R M) {l' : List (InvertibleQuadraticVector Q)}
    (l₁ l l₂ l₃ : List (InvertibleQuadraticVector Q))
    (h : l'.Perm (l₁ ++ l ++ l₂ ++ l ++ l₃)) :
    cliffordInvertibleVectorProductSpinorNormClass Q l' =
      cliffordInvertibleVectorProductSpinorNormClass Q (l₁ ++ l₂ ++ l₃) := by sorry
