-- Prove2me | Theorems.hex_98.hex_ac.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_rightTranslate_mul__af4139ea6e7c
-- name    : P2M_GroundTheory_Automorphic_AutomorphicForm_rightTranslate_mul__af4139ea6e7c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:16:17.973238+00:00
-- url     : https://prove2.me/theorems/98aca2f7-5230-59c4-bc43-2202fd5f8fe7
-- title:
--   P2 M Ground Theory Automorphic Automorphic Form right Translate mul  af4139ea6e7c: P2 M Ground Theory Automorphic Automorphic Form right Translate mul  af4139ea6e7c
-- statement:
--   The P2 M Ground Theory Automorphic Automorphic Form right Translate mul  af4139ea6e7c construction uses the P2 M Ground Theory Automorphic Automorphic Form right Translate mul  af4139ea6e7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Uniform.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Uniform.lean#L86-L89

import Mathlib
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction

theorem P2M_GroundTheory_Automorphic_AutomorphicForm_rightTranslate_mul__af4139ea6e7c {M : Type*} [Semigroup M] {F : Type*} (a b : M)
    (f : M → F) : rightTranslate (a * b) f = rightTranslate a (rightTranslate b f) := by sorry

alias «GroundTheory».«Automorphic».«AutomorphicForm».«rightTranslate_mul'» := P2M_GroundTheory_Automorphic_AutomorphicForm_rightTranslate_mul__af4139ea6e7c
