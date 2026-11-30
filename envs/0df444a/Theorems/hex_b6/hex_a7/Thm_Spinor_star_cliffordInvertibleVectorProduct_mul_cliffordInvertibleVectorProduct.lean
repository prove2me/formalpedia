-- Prove2me | Theorems.hex_b6.hex_a7.Thm_Spinor_star_cliffordInvertibleVectorProduct_mul_cliffordInvertibleVectorProduct
-- name    : Spinor.star_cliffordInvertibleVectorProduct_mul_cliffordInvertibleVectorProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:55:56.50983+00:00
-- url     : https://prove2.me/theorems/b6a7ef65-0acf-5832-9bca-6ac0ee49bfc5
-- title:
--   Spinor: star clifford Invertible Vector Product mul clifford Invertible Vector Product
-- statement:
--   The Clifford conjugation norm formula for a product of invertible vectors, stated with the
--   scalar packaged as a unit.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L216-L224
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L216-L224

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.star_cliffordInvertibleVectorProduct_mul_cliffordInvertibleVectorProduct
    (Q : QuadraticForm R M) (l : List (InvertibleQuadraticVector Q)) :
    star (cliffordVectorProduct Q (l.map Subtype.val)) *
        cliffordVectorProduct Q (l.map Subtype.val) =
      algebraMap R (CliffordAlgebra Q)
        (cliffordInvertibleVectorProductNormUnit Q l : R) := by sorry
