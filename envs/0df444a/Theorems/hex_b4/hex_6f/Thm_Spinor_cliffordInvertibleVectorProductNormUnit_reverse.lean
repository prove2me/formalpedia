-- Prove2me | Theorems.hex_b4.hex_6f.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_reverse
-- name    : Spinor.cliffordInvertibleVectorProductNormUnit_reverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:54:50.536682+00:00
-- url     : https://prove2.me/theorems/b46ff1f3-f9d9-5d37-bb97-2888f1668391
-- title:
--   Spinor: clifford Invertible Vector Product Norm Unit reverse
-- statement:
--   The Spinor construction uses the clifford Invertible Vector Product Norm Unit reverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L184-L188
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L184-L188

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordInvertibleVectorProductNormUnit_reverse (Q : QuadraticForm R M)
    (l : List (InvertibleQuadraticVector Q)) :
    cliffordInvertibleVectorProductNormUnit Q l.reverse =
      cliffordInvertibleVectorProductNormUnit Q l := by sorry
