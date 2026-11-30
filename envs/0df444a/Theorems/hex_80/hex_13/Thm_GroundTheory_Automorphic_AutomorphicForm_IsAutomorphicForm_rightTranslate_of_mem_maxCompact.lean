-- Prove2me | Theorems.hex_80.hex_13.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_rightTranslate_of_mem_maxCompact
-- name    : GroundTheory.Automorphic.AutomorphicForm.IsAutomorphicForm.rightTranslate_of_mem_maxCompact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:39:42.693446+00:00
-- url     : https://prove2.me/theorems/80137120-feaf-545a-b6fa-fc4a490f622a
-- title:
--   Is Automorphic Form: right Translate of mem max Compact
-- statement:
--   The Is Automorphic Form construction uses the right Translate of mem max Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Translation.lean#L276-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Translation.lean#L276-L280

import Mathlib
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_12.hex_f2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Translation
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
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction

theorem GroundTheory.Automorphic.AutomorphicForm.IsAutomorphicForm.rightTranslate_of_mem_maxCompact {φ : AdelicGLn.AdelicGL K n → ℂ}
    (hφ : IsAutomorphicForm φ) {k : AdelicGLn.AdelicGL K n} (hk : k ∈ maxCompact) :
    IsAutomorphicForm (rightTranslate k φ) := by sorry
