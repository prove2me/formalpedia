-- Prove2me | Theorems.hex_75.hex_69.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_reverse
-- name    : Spinor.cliffordInvertibleVectorProductSpinorNormClass_reverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:55:21.307163+00:00
-- url     : https://prove2.me/theorems/7569a00c-4dbb-59e7-93dd-154bdddb2071
-- title:
--   Spinor: clifford Invertible Vector Product Spinor Norm Class reverse
-- statement:
--   The Spinor construction uses the clifford Invertible Vector Product Spinor Norm Class reverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L263-L267
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L263-L267

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordInvertibleVectorProductSpinorNormClass_reverse (Q : QuadraticForm R M)
    (l : List (InvertibleQuadraticVector Q)) :
    cliffordInvertibleVectorProductSpinorNormClass Q l.reverse =
      cliffordInvertibleVectorProductSpinorNormClass Q l := by sorry
