-- Prove2me | Theorems.hex_b0.hex_c5.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_sq_spinorNormClass_eq_one
-- name    : Spinor.cliffordInvertibleVectorProductNormUnit_sq_spinorNormClass_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:55:45.957845+00:00
-- url     : https://prove2.me/theorems/b0c56bf8-e33e-5755-a37e-c3161ea8edaf
-- title:
--   Spinor: clifford Invertible Vector Product Norm Unit sq spinor Norm Class eq one
-- statement:
--   The Spinor construction uses the clifford Invertible Vector Product Norm Unit sq spinor Norm Class eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L276-L281
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L276-L281

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordInvertibleVectorProductNormUnit_sq_spinorNormClass_eq_one
    (Q : QuadraticForm R M) (l : List (InvertibleQuadraticVector Q)) :
    ((cliffordInvertibleVectorProductNormUnit Q l ^ 2 : Rˣ) :
      Rˣ ⧸ MonoidHom.range (powMonoidHom (α := Rˣ) 2)) = 1 := by sorry
