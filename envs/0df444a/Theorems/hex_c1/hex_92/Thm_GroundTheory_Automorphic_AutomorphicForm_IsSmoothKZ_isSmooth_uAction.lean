-- Prove2me | Theorems.hex_c1.hex_92.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_isSmooth_uAction
-- name    : GroundTheory.Automorphic.AutomorphicForm.IsSmoothKZ.isSmooth_uAction
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:30:02.928145+00:00
-- url     : https://prove2.me/theorems/c1926dc6-75a8-5735-abfa-4df033255c43
-- title:
--   Is Smooth KZ: is Smooth u Action
-- statement:
--   The Is Smooth KZ construction uses the is Smooth u Action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/SmoothKZ.lean#L124-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/SmoothKZ.lean#L124-L133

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

theorem GroundTheory.Automorphic.AutomorphicForm.IsSmoothKZ.isSmooth_uAction {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsSmoothKZ φ)
    (u : UEnv K n) : IsSmooth (uAction u ⟨φ, hφ.isSmooth.1⟩ : AdelicGLn.AdelicGL K n → ℂ) := by sorry
