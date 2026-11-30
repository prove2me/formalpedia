-- Prove2me | Theorems.hex_52.hex_2f.Thm_Spinor_cliffordVectorProductNormScalar_append
-- name    : Spinor.cliffordVectorProductNormScalar_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:54:33.130927+00:00
-- url     : https://prove2.me/theorems/522f54fb-8bf8-51f6-94bd-4c387af600c5
-- title:
--   Spinor: clifford Vector Product Norm Scalar append
-- statement:
--   The Spinor construction uses the clifford Vector Product Norm Scalar append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L81-L84
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L81-L84

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordVectorProductNormScalar_append (Q : QuadraticForm R M) (l₁ l₂ : List M) :
    cliffordVectorProductNormScalar Q (l₁ ++ l₂) =
      cliffordVectorProductNormScalar Q l₁ * cliffordVectorProductNormScalar Q l₂ := by sorry
