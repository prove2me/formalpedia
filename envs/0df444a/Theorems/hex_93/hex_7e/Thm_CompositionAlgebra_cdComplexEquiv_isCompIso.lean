-- Prove2me | Theorems.hex_93.hex_7e.Thm_CompositionAlgebra_cdComplexEquiv_isCompIso
-- name    : CompositionAlgebra.cdComplexEquiv_isCompIso
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:43:33.171216+00:00
-- url     : https://prove2.me/theorems/937ebeb2-bf82-4b62-b7d0-c3e7ade1f949
-- title:
--   Composition Algebra: cd Complex Equiv is Comp Iso
-- statement:
--   The Composition Algebra construction uses the cd Complex Equiv is Comp Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Isomorphisms.lean#L203-L210
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Isomorphisms.lean#L203-L210

import Definitions.hex_71.hex_d9.Def_CompositionAlgebras_Composition_CayleyDickson
import Definitions.hex_a6.hex_2f.Def_CompositionAlgebras_Composition_Instances
import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
set_option autoImplicit true
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
open CompositionAlgebra
open scoped Quaternion
open CompositionAlgebra

theorem CompositionAlgebra.cdComplexEquiv_isCompIso : IsCompIso cdComplexEquiv := by sorry
