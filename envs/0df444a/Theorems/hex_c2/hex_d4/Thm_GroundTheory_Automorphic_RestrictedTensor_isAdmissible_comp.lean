-- Prove2me | Theorems.hex_c2.hex_d4.Thm_GroundTheory_Automorphic_RestrictedTensor_isAdmissible_comp
-- name    : GroundTheory.Automorphic.RestrictedTensor.isAdmissible_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:36:49.526688+00:00
-- url     : https://prove2.me/theorems/c2d40b63-f59a-598b-a059-4b3beac87ca1
-- title:
--   Restricted Tensor: is Admissible comp
-- statement:
--   The Restricted Tensor construction uses the is Admissible comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/GeneralLinearIntegers.lean#L27-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/GeneralLinearIntegers.lean#L27-L47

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

theorem GroundTheory.Automorphic.RestrictedTensor.isAdmissible_comp (hρ : IsAdmissible ρ) (e : G₁ ≃ₜ* G₂) :
    IsAdmissible (ρ.comp e.toMulEquiv.toMonoidHom) := by sorry
