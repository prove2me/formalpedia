-- Prove2me | Theorems.hex_be.hex_5c.Thm_CompositionAlgebra_cdQuaternionEquiv_coords
-- name    : CompositionAlgebra.cdQuaternionEquiv_coords
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:43:31.523999+00:00
-- url     : https://prove2.me/theorems/be5c5e8d-3ace-4526-9b46-3737091cd64d
-- title:
--   Composition Algebra: cd Quaternion Equiv coords
-- statement:
--   The Composition Algebra construction uses the cd Quaternion Equiv coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Isomorphisms.lean#L231-L233
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Isomorphisms.lean#L231-L233

import Definitions.hex_71.hex_d9.Def_CompositionAlgebras_Composition_CayleyDickson
import Definitions.hex_a6.hex_2f.Def_CompositionAlgebras_Composition_Instances
import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
set_option autoImplicit true
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
open CompositionAlgebra
open scoped Quaternion
open CompositionAlgebra

theorem CompositionAlgebra.cdQuaternionEquiv_coords (x : CD ℍ[ℝ]) :
    (cdQuaternionEquiv x).coords = ![x.fst.re, x.fst.imI, x.fst.imJ, x.snd.re,
      x.fst.imK, x.snd.imJ, -x.snd.imK, x.snd.imI] := by sorry

attribute [defeq] CompositionAlgebra.cdQuaternionEquiv_coords
