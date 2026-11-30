-- Prove2me | Theorems.hex_b8.hex_8b.Thm_Spinor_coe_cliffordInvertibleVectorProductNormUnit
-- name    : Spinor.coe_cliffordInvertibleVectorProductNormUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:55:05.301545+00:00
-- url     : https://prove2.me/theorems/b88b3875-6051-57d0-8901-223c5754c59a
-- title:
--   Spinor: coe clifford Invertible Vector Product Norm Unit
-- statement:
--   The Spinor construction uses the coe clifford Invertible Vector Product Norm Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L191-L203
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L191-L203

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.coe_cliffordInvertibleVectorProductNormUnit (Q : QuadraticForm R M)
    (l : List (InvertibleQuadraticVector Q)) :
    (cliffordInvertibleVectorProductNormUnit Q l : R) =
      cliffordVectorProductNormScalar Q (l.map Subtype.val) := by sorry
