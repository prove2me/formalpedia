-- Prove2me | Theorems.hex_d9.hex_c7.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_isKFinite_uAction
-- name    : GroundTheory.Automorphic.AutomorphicForm.IsSmoothKZ.isKFinite_uAction
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:31:56.662357+00:00
-- url     : https://prove2.me/theorems/d9c747e7-1df9-4b6a-8cec-5139ddbbdb77
-- title:
--   Is Smooth KZ: is KFinite u Action
-- statement:
--   The Is Smooth KZ construction uses the is KFinite u Action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/SmoothKZ.lean#L135-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/SmoothKZ.lean#L135-L194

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

theorem GroundTheory.Automorphic.AutomorphicForm.IsSmoothKZ.isKFinite_uAction {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsSmoothKZ φ)
    (u : UEnv K n) : IsKFinite (uAction u ⟨φ, hφ.isSmooth.1⟩ : AdelicGLn.AdelicGL K n → ℂ) := by sorry
