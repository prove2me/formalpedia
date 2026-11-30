-- Prove2me | Theorems.hex_9a.hex_88.Thm_CompositionAlgebra_CD_nf_eq
-- name    : CompositionAlgebra.CD.nf_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:30.688486+00:00
-- url     : https://prove2.me/theorems/9a88cf48-76d0-5cc1-8f80-f6146b07a81a
-- title:
--   CD: nf eq
-- statement:
--   The CD construction uses the nf eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/CayleyDickson.lean#L212-L212
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/CayleyDickson.lean#L212-L212

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Definitions.hex_71.hex_d9.Def_CompositionAlgebras_Composition_CayleyDickson
set_option autoImplicit true
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
open CompositionAlgebra
universe u
variable {D : Type u} [Ring D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D] [Nontrivial D]

theorem CompositionAlgebra.CD.nf_eq (x : CD D) : nf x = nf x.fst + nf x.snd := by sorry

attribute [defeq] CompositionAlgebra.CD.nf_eq
