-- Prove2me | Theorems.hex_c5.hex_91.Thm_Spinor_cliffordVectorProduct_cons
-- name    : Spinor.cliffordVectorProduct_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:54:32.326403+00:00
-- url     : https://prove2.me/theorems/c5910d97-0020-5047-99d5-e3226ab84a5f
-- title:
--   Spinor: clifford Vector Product cons
-- statement:
--   The Spinor construction uses the clifford Vector Product cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L56-L58
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L56-L58

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordVectorProduct_cons (Q : QuadraticForm R M) (m : M) (l : List M) :
    cliffordVectorProduct Q (m :: l) =
      CliffordAlgebra.ι Q m * cliffordVectorProduct Q l := by sorry

attribute [defeq] Spinor.cliffordVectorProduct_cons
