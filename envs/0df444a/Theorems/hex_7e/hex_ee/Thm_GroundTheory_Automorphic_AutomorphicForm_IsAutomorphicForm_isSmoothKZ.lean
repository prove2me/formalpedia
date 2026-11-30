-- Prove2me | Theorems.hex_7e.hex_ee.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_isSmoothKZ
-- name    : GroundTheory.Automorphic.AutomorphicForm.IsAutomorphicForm.isSmoothKZ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:30:02.747234+00:00
-- url     : https://prove2.me/theorems/7eeeff64-15b9-5829-b4f3-f72f4af3e598
-- title:
--   Is Automorphic Form: is Smooth KZ
-- statement:
--   The Is Automorphic Form construction uses the is Smooth KZ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/SmoothKZ.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/SmoothKZ.lean#L79-L81

import Mathlib
import Definitions.hex_12.hex_f2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Translation
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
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
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction

theorem GroundTheory.Automorphic.AutomorphicForm.IsAutomorphicForm.isSmoothKZ {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsAutomorphicForm φ) :
    IsSmoothKZ φ := by sorry
