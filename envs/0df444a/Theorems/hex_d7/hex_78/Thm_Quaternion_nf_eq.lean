-- Prove2me | Theorems.hex_d7.hex_78.Thm_Quaternion_nf_eq
-- name    : Quaternion.nf_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T08:06:07.863051+00:00
-- url     : https://prove2.me/theorems/d7788236-9810-59b0-b1a2-e1a2bc73b694
-- title:
--   Quaternion: nf eq
-- statement:
--   The Quaternion construction uses the nf eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Isomorphisms.lean#L149-L150
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Isomorphisms.lean#L149-L150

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

theorem Quaternion.nf_eq (q : ℍ[ℝ]) :
    nf q = q.re * q.re + q.imI * q.imI + q.imJ * q.imJ + q.imK * q.imK := by sorry
