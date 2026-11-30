-- Prove2me | Theorems.hex_b1.hex_7a.Thm_GroundTheory_Automorphic_AutomorphicForm_constantTerm_rightTranslate
-- name    : GroundTheory.Automorphic.AutomorphicForm.constantTerm_rightTranslate
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:19:01.507813+00:00
-- url     : https://prove2.me/theorems/b17ae04d-02e8-53b3-bbf0-7ac44239305c
-- title:
--   Automorphic Form: constant Term right Translate
-- statement:
--   The Automorphic Form construction uses the constant Term right Translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ConstantTerm.lean#L197-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ConstantTerm.lean#L197-L199

import Mathlib
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n r : ℕ}
variable (K n r)
variable {K n r}

theorem GroundTheory.Automorphic.AutomorphicForm.constantTerm_rightTranslate (φ : AdelicGLn.AdelicGL K n → ℂ) (h g : AdelicGLn.AdelicGL K n) :
    constantTerm r (rightTranslate h φ) g = constantTerm r φ (g * h) := by sorry
