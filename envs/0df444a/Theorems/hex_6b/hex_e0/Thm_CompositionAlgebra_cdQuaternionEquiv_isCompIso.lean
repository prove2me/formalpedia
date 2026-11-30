-- Prove2me | Theorems.hex_6b.hex_e0.Thm_CompositionAlgebra_cdQuaternionEquiv_isCompIso
-- name    : CompositionAlgebra.cdQuaternionEquiv_isCompIso
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:43:29.499286+00:00
-- url     : https://prove2.me/theorems/6be07dc7-03f1-490e-b7ac-f51e09b4ab2d
-- title:
--   Composition Algebra: cd Quaternion Equiv is Comp Iso
-- statement:
--   The Composition Algebra construction uses the cd Quaternion Equiv is Comp Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Isomorphisms.lean#L235-L245
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Isomorphisms.lean#L235-L245

import Definitions.hex_71.hex_d9.Def_CompositionAlgebras_Composition_CayleyDickson
import Definitions.hex_a6.hex_2f.Def_CompositionAlgebras_Composition_Instances
import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
set_option autoImplicit true
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
open CompositionAlgebra
open scoped Quaternion
open CompositionAlgebra

theorem CompositionAlgebra.cdQuaternionEquiv_isCompIso : IsCompIso cdQuaternionEquiv := by sorry
