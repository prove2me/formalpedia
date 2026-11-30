-- Prove2me | Theorems.hex_74.hex_2c.Thm_Spinor_cliffordVectorProduct_map_invertibleQuadraticVector_val
-- name    : Spinor.cliffordVectorProduct_map_invertibleQuadraticVector_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:55:05.859508+00:00
-- url     : https://prove2.me/theorems/742cb78c-638b-5c16-ad81-cb6f9c265ca5
-- title:
--   Spinor: clifford Vector Product map invertible Quadratic Vector val
-- statement:
--   The Spinor construction uses the clifford Vector Product map invertible Quadratic Vector val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L206-L212
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L206-L212

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordVectorProduct_map_invertibleQuadraticVector_val
    (Q : QuadraticForm R M) (l : List (InvertibleQuadraticVector Q)) :
    cliffordVectorProduct Q (l.map Subtype.val) =
      (l.map fun m => CliffordAlgebra.ι Q m.1).prod := by sorry
