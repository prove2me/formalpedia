-- Prove2me | Theorems.hex_be.hex_ac.Thm_CompositionAlgebra_CD_ip_eq
-- name    : CompositionAlgebra.CD.ip_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:55.378095+00:00
-- url     : https://prove2.me/theorems/beac57c7-da66-40a7-b801-31f34567618a
-- title:
--   CD: ip eq
-- statement:
--   The CD construction uses the ip eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/CayleyDickson.lean#L214-L214
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/CayleyDickson.lean#L214-L214

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Definitions.hex_71.hex_d9.Def_CompositionAlgebras_Composition_CayleyDickson
set_option autoImplicit true
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
open CompositionAlgebra
universe u
variable {D : Type u} [Ring D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D] [Nontrivial D]

theorem CompositionAlgebra.CD.ip_eq (x y : CD D) : ip x y = ip x.fst y.fst + ip x.snd y.snd := by sorry

attribute [defeq] CompositionAlgebra.CD.ip_eq
