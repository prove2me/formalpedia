-- Prove2me | Theorems.hex_9c.hex_5d.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_rightTranslate_finEmb
-- name    : GroundTheory.Automorphic.AutomorphicForm.IsSmoothKZ.rightTranslate_finEmb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:36:36.927123+00:00
-- url     : https://prove2.me/theorems/9c5d99f6-573d-4009-aa01-467728988bff
-- title:
--   Is Smooth KZ: right Translate fin Emb
-- statement:
--   The Is Smooth KZ construction uses the right Translate fin Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/SmoothKZ.lean#L203-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/SmoothKZ.lean#L203-L208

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

theorem GroundTheory.Automorphic.AutomorphicForm.IsSmoothKZ.rightTranslate_finEmb {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsSmoothKZ φ)
    (h : AdelicGLn.FiniteAdelicGL K n) : IsSmoothKZ (rightTranslate (finEmb K n h) φ) := by sorry
