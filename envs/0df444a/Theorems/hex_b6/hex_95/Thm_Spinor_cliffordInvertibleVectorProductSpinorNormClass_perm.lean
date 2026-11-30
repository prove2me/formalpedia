-- Prove2me | Theorems.hex_b6.hex_95.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_perm
-- name    : Spinor.cliffordInvertibleVectorProductSpinorNormClass_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:55:15.956592+00:00
-- url     : https://prove2.me/theorems/b695bea7-09d6-5976-8c10-d4739b1b62d8
-- title:
--   Spinor: clifford Invertible Vector Product Spinor Norm Class perm
-- statement:
--   The Spinor construction uses the clifford Invertible Vector Product Spinor Norm Class perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L255-L260
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L255-L260

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordInvertibleVectorProductSpinorNormClass_perm (Q : QuadraticForm R M)
    {l₁ l₂ : List (InvertibleQuadraticVector Q)} (h : l₁.Perm l₂) :
    cliffordInvertibleVectorProductSpinorNormClass Q l₁ =
      cliffordInvertibleVectorProductSpinorNormClass Q l₂ := by sorry
