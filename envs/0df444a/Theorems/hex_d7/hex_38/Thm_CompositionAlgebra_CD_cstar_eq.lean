-- Prove2me | Theorems.hex_d7.hex_38.Thm_CompositionAlgebra_CD_cstar_eq
-- name    : CompositionAlgebra.CD.cstar_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:47.746559+00:00
-- url     : https://prove2.me/theorems/d7386059-2deb-4c99-8a8b-433f40a3415b
-- title:
--   CD: cstar eq
-- statement:
--   The conjugation of the double negates the second component.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/CayleyDickson.lean#L217-L219
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/CayleyDickson.lean#L217-L219

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Definitions.hex_71.hex_d9.Def_CompositionAlgebras_Composition_CayleyDickson
set_option autoImplicit true
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
open CompositionAlgebra
universe u
variable {D : Type u} [Ring D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D] [Nontrivial D]

theorem CompositionAlgebra.CD.cstar_eq (x : CD D) : cstar x = CD.mk (cstar x.fst) (-x.snd) := by sorry
