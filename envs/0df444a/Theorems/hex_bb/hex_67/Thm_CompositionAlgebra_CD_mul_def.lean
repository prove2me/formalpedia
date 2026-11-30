-- Prove2me | Theorems.hex_bb.hex_67.Thm_CompositionAlgebra_CD_mul_def
-- name    : CompositionAlgebra.CD.mul_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:45.295871+00:00
-- url     : https://prove2.me/theorems/bb67233d-b575-418a-82f5-5e21f1b96f6c
-- title:
--   CD: mul def
-- statement:
--   The CD construction uses the mul def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/CayleyDickson.lean#L119-L120
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/CayleyDickson.lean#L119-L120

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Definitions.hex_71.hex_d9.Def_CompositionAlgebras_Composition_CayleyDickson
set_option autoImplicit true
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
open CompositionAlgebra
universe u
open CompositionAlgebra.CD
variable {D : Type u} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
variable [CompositionAlgebra D]

theorem CompositionAlgebra.CD.mul_def (a b c d : D) :
    mk a b * mk c d = mk (a * c - cstar d * b) (d * a + b * cstar c) := by sorry
