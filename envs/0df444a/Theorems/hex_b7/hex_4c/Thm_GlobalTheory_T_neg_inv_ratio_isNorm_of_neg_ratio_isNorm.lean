-- Prove2me | Theorems.hex_b7.hex_4c.Thm_GlobalTheory_T_neg_inv_ratio_isNorm_of_neg_ratio_isNorm
-- name    : GlobalTheory.T.neg_inv_ratio_isNorm_of_neg_ratio_isNorm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:37:23.646294+00:00
-- url     : https://prove2.me/theorems/b74c25d9-4501-5c3a-a68d-e140d2a2714c
-- title:
--   T: neg inv ratio is Norm of neg ratio is Norm
-- statement:
--   The T construction uses the neg inv ratio is Norm of neg ratio is Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegInvRatioIsNormOfNegRatioIsNormStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegInvRatioIsNormOfNegRatioIsNormStatement.lean#L8-L9

import Mathlib
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegInvRatioIsNormOfNegRatioIsNorm
import Mathlib
import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
import Definitions.hex_28.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegInvRatioIsNormOfNegRatioIsNormStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.QSA GlobalTheory.PlaneSU
open scoped TensorProduct Quaternion
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.neg_inv_ratio_isNorm_of_neg_ratio_isNorm : ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (δ : F) (b : Module.Basis (Fin 2) F E), b 0 = 1 → σ (b 1) = -b 1 → b 1 * b 1 = algebraMap F E δ → ∀ f₁ f₂ : F, f₁ ≠ 0 → f₂ ≠ 0 → ∀ (R : Type) [CommRing R] [Algebra F R] (ε : R) (t : R ⊗[F] E), algebraMap R (R ⊗[F] E) ε * (t * sigR R σ t + algebraMap F (R ⊗[F] E) (f₁ / f₂)) = 0 → ∃ p q : R, ε * (algebraMap F R (-(f₂ / f₁)) - (p ^ 2 - algebraMap F R δ * q ^ 2)) = 0 := by sorry
