-- Prove2me | Theorems.hex_ba.hex_53.Thm_UpperTheory_Lit_HoweDuality_position_apply
-- name    : UpperTheory.Lit.HoweDuality.position_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:10:08.837374+00:00
-- url     : https://prove2.me/theorems/ba5399b4-63a2-4277-b25a-b60c967347a0
-- title:
--   Howe Duality: position apply
-- statement:
--   The Howe Duality construction uses the position apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/HoweDuality/FactorApply.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/HoweDuality/FactorApply.lean#L39-L40

import Mathlib
import Definitions.hex_13.hex_16.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_FactorApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.HoweDuality
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M₀ : Type} [AddCommGroup M₀] [Module ℂ M₀]
  {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
omit [Fintype ι]

theorem UpperTheory.Lit.HoweDuality.position_apply (i : ι) (r : M₀ × ∀ j, M j) (x : M i) :
    intersection_update_fsHerm_neg_one i r x = r.1 ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ (Function.update r.2 i x) := by sorry
