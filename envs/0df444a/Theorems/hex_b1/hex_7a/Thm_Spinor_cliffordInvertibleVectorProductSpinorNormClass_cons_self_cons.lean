-- Prove2me | Theorems.hex_b1.hex_7a.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_cons_self_cons
-- name    : Spinor.cliffordInvertibleVectorProductSpinorNormClass_cons_self_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:55:16.229593+00:00
-- url     : https://prove2.me/theorems/b17a98e9-d14c-54b3-8fb4-d9dd2496829f
-- title:
--   Spinor: clifford Invertible Vector Product Spinor Norm Class cons self cons
-- statement:
--   The Spinor construction uses the clifford Invertible Vector Product Spinor Norm Class cons self cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L294-L309
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L294-L309

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordInvertibleVectorProductSpinorNormClass_cons_self_cons
    (Q : QuadraticForm R M) (m : InvertibleQuadraticVector Q)
    (l : List (InvertibleQuadraticVector Q)) :
    cliffordInvertibleVectorProductSpinorNormClass Q (m :: m :: l) =
      cliffordInvertibleVectorProductSpinorNormClass Q l := by sorry
