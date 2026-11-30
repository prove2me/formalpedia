-- Prove2me | Theorems.hex_83.hex_8e.Thm_Octonion_nf_eq
-- name    : Octonion.nf_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T08:06:36.539688+00:00
-- url     : https://prove2.me/theorems/838e89b5-e790-4174-af1c-b178abdb33f4
-- title:
--   Octonion: nf eq
-- statement:
--   The Octonion construction uses the nf eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Isomorphisms.lean#L152-L157
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Isomorphisms.lean#L152-L157

import Definitions.hex_71.hex_d9.Def_CompositionAlgebras_Composition_CayleyDickson
import Definitions.hex_a6.hex_2f.Def_CompositionAlgebras_Composition_Instances
import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
import Theorems.hex_d0.hex_f4.Thm_Complex_nf_eq
import Theorems.hex_9a.hex_88.Thm_CompositionAlgebra_CD_nf_eq
import Theorems.hex_90.hex_58.Thm_Real_nf_eq
attribute [local simp] CompositionAlgebra.CD.nf_eq


set_option autoImplicit true
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
open CompositionAlgebra
open scoped Quaternion

theorem Octonion.nf_eq (o : Octonion) :
    nf o = o.coords 0 * o.coords 0 + o.coords 1 * o.coords 1 + o.coords 2 * o.coords 2 +
      o.coords 3 * o.coords 3 + o.coords 4 * o.coords 4 + o.coords 5 * o.coords 5 +
      o.coords 6 * o.coords 6 + o.coords 7 * o.coords 7 := by sorry
