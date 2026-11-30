-- Prove2me | Theorems.hex_88.hex_29.Thm_GlobalTheory_CMNorm_lam_apply
-- name    : GlobalTheory.CMNorm.lam_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:46:33.578821+00:00
-- url     : https://prove2.me/theorems/88290d1e-7df3-5bc1-b1e1-2619b022762d
-- title:
--   CMNorm: lam apply
-- statement:
--   The CMNorm construction uses the lam apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateLinearTensorModuleDecomposition.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateLinearTensorModuleDecomposition.lean#L59-L60

import Mathlib
import Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMNorm
open Matrix
variable {A R Λ : Type} [CommRing A] [CommRing R] [CommRing Λ] [Algebra A R]

theorem GlobalTheory.CMNorm.lam_apply {T₁ : Type} [AddCommGroup T₁] [Module A T₁] (e₁ : LinearMap.BilinForm A T₁)
    (f₁ : (Unit → R) ≃ₗ[A] T₁) (r : R) : lam e₁ f₁ r = e₁ (f₁ (r • (1 : Unit → R))) (f₁ 1) := by sorry
