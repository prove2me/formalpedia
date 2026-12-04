-- Prove2me | Theorems.hex_8d.hex_07.Thm_GroundTheory_Automorphic_RestrictedTensor_isSmooth_comp
-- name    : GroundTheory.Automorphic.RestrictedTensor.isSmooth_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:14:21.348903+00:00
-- url     : https://prove2.me/theorems/8d07d0a8-74f7-569b-bf9e-9ff4f400c835
-- title:
--   Restricted Tensor: is Smooth comp
-- statement:
--   The Restricted Tensor construction uses the is Smooth comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/GeneralLinearIntegers.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/GeneralLinearIntegers.lean#L24-L25

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_1d.hex_c8.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Existence
import Definitions.hex_cf.hex_61.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Uniqueness
import Definitions.hex_2f.hex_8e.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GeneralLinearIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open Filter Function Module Set NumberField IsDedekindDomain
open scoped _root_.RestrictedProduct
open GroundTheory.Automorphic.RestrictedTensor
variable {G₁ G₂ : Type*} [Group G₁] [Group G₂] [TopologicalSpace G₁] [TopologicalSpace G₂]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G₂ V}

theorem GroundTheory.Automorphic.RestrictedTensor.isSmooth_comp (hρ : IsSmooth ρ) {f : G₁ →* G₂} (hf : Continuous f) :
    IsSmooth (ρ.comp f) := by sorry
