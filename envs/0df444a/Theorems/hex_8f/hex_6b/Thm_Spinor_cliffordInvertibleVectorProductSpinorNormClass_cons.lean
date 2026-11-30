-- Prove2me | Theorems.hex_8f.hex_6b.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_cons
-- name    : Spinor.cliffordInvertibleVectorProductSpinorNormClass_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:55:06.26314+00:00
-- url     : https://prove2.me/theorems/8f6b6830-f50b-5915-a6a7-cedfc3d01f57
-- title:
--   Spinor: clifford Invertible Vector Product Spinor Norm Class cons
-- statement:
--   The Spinor construction uses the clifford Invertible Vector Product Spinor Norm Class cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L239-L245
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L239-L245

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordInvertibleVectorProductSpinorNormClass_cons (Q : QuadraticForm R M)
    (m : InvertibleQuadraticVector Q) (l : List (InvertibleQuadraticVector Q)) :
    cliffordInvertibleVectorProductSpinorNormClass Q (m :: l) =
      (cliffordInvertibleVectorNormUnit Q m :
        Rˣ ⧸ MonoidHom.range (powMonoidHom (α := Rˣ) 2)) *
        cliffordInvertibleVectorProductSpinorNormClass Q l := by sorry

attribute [defeq] Spinor.cliffordInvertibleVectorProductSpinorNormClass_cons
