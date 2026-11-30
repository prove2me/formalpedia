-- Prove2me | Theorems.hex_cb.hex_69.Thm_GroundTheory_Automorphic_RestrictedTensor_exists_contractRight_ne_zero
-- name    : GroundTheory.Automorphic.RestrictedTensor.exists_contractRight_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T01:20:56.642251+00:00
-- url     : https://prove2.me/theorems/cb69fe98-8061-475d-afdd-fdfcd651f45c
-- title:
--   Restricted Tensor: exists contract Right ne zero
-- statement:
--   The Restricted Tensor construction uses the exists contract Right ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/TwoFactorUnique.lean#L32-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/TwoFactorUnique.lean#L32-L51

import Mathlib
import Definitions.hex_94.hex_08.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_TwoFactor
import Definitions.hex_57.hex_1c.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_TwoFactorUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.RestrictedTensor
open Module Set TensorProduct
open scoped TensorProduct
variable {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
  {V₁ V₂ V₁' V₂' : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup V₁'] [Module ℂ V₁'] [AddCommGroup V₂'] [Module ℂ V₂']

theorem GroundTheory.Automorphic.RestrictedTensor.exists_contractRight_ne_zero {z : V₁ ⊗[ℂ] V₂} (hz : z ≠ 0) :
    ∃ l : Dual ℂ V₂, contractRight l z ≠ 0 := by sorry
