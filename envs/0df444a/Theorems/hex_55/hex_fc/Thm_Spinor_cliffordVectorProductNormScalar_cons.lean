-- Prove2me | Theorems.hex_55.hex_fc.Thm_Spinor_cliffordVectorProductNormScalar_cons
-- name    : Spinor.cliffordVectorProductNormScalar_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:54:37.812049+00:00
-- url     : https://prove2.me/theorems/55fc49f1-2441-49b4-8fec-d1f8d5cdc5a9
-- title:
--   Spinor: clifford Vector Product Norm Scalar cons
-- statement:
--   The Spinor construction uses the clifford Vector Product Norm Scalar cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L76-L78
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L76-L78

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordVectorProductNormScalar_cons (Q : QuadraticForm R M) (m : M) (l : List M) :
    cliffordVectorProductNormScalar Q (m :: l) =
      (-Q m) * cliffordVectorProductNormScalar Q l := by sorry

attribute [defeq] Spinor.cliffordVectorProductNormScalar_cons
