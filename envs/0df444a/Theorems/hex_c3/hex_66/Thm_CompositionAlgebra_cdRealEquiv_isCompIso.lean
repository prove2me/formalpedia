-- Prove2me | Theorems.hex_c3.hex_66.Thm_CompositionAlgebra_cdRealEquiv_isCompIso
-- name    : CompositionAlgebra.cdRealEquiv_isCompIso
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:43:21.411046+00:00
-- url     : https://prove2.me/theorems/c36675f2-02ee-4400-9125-6e71076f5bb6
-- title:
--   Composition Algebra: cd Real Equiv is Comp Iso
-- statement:
--   The Composition Algebra construction uses the cd Real Equiv is Comp Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Isomorphisms.lean#L175-L179
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Isomorphisms.lean#L175-L179

import Definitions.hex_71.hex_d9.Def_CompositionAlgebras_Composition_CayleyDickson
import Definitions.hex_a6.hex_2f.Def_CompositionAlgebras_Composition_Instances
import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
set_option autoImplicit true
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
open CompositionAlgebra
open scoped Quaternion
open CompositionAlgebra

theorem CompositionAlgebra.cdRealEquiv_isCompIso : IsCompIso cdRealEquiv := by sorry
