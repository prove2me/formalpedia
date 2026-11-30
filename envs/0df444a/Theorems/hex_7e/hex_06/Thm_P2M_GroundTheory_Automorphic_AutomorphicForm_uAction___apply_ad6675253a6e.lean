-- Prove2me | Theorems.hex_7e.hex_06.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_uAction___apply_ad6675253a6e
-- name    : P2M_GroundTheory_Automorphic_AutomorphicForm_uAction___apply_ad6675253a6e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:30:25.374792+00:00
-- url     : https://prove2.me/theorems/7e065348-7a66-5be2-9ca4-3c0a5fa249c1
-- title:
--   P2 M Ground Theory Automorphic Automorphic Form u Action   apply ad6675253a6e: P2 M Ground Theory Automorphic Automorphic Form u Action   apply ad6675253a6e
-- statement:
--   The P2 M Ground Theory Automorphic Automorphic Form u Action   apply ad6675253a6e construction uses the P2 M Ground Theory Automorphic Automorphic Form u Action   apply ad6675253a6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ArchSliceUAction.lean#L113-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ArchSliceUAction.lean#L113-L121

import Mathlib
import Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
import Definitions.hex_cc.hex_16.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_LeftTranslate
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_a0.hex_43.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ArchSliceUAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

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

theorem P2M_GroundTheory_Automorphic_AutomorphicForm_uAction___apply_ad6675253a6e (X : (isExpLieAlgebra K n).lieSubalgebra) (φ : archSmooth K n)
    (g : AdelicGLn.AdelicGL K n) :
    (uAction (UniversalEnvelopingAlgebra.ι ℝ X) φ : AdelicGLn.AdelicGL K n → ℂ) g =
      (isExpLieAlgebra K n).rightDeriv ((isExpLieAlgebra K n).ofLie X) (archSlice φ g) 1 := by sorry

alias «GroundTheory».«Automorphic».«AutomorphicForm».«uAction_ι_apply» := P2M_GroundTheory_Automorphic_AutomorphicForm_uAction___apply_ad6675253a6e
