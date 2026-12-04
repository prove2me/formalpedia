-- Prove2me | Theorems.hex_99.hex_54.Thm_GlobalTheory_PlaneSU_planeFacts_gram_apply
-- name    : GlobalTheory.PlaneSU.planeFacts_gram_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:44:06.838101+00:00
-- url     : https://prove2.me/theorems/9954b9d1-0b60-581e-8cf6-98f980efa491
-- title:
--   Plane SU: plane Facts gram apply
-- statement:
--   The Plane SU construction uses the plane Facts gram apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthogonalAnisotropicPairPlaneMatricesFacts.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthogonalAnisotropicPairPlaneMatricesFacts.lean#L29-L35

import Mathlib
import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
import Definitions.hex_8b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalAnisotropicPairPlaneMatricesFacts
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
noncomputable section
open GlobalTheory GlobalTheory.PlaneSU
open Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] {M : ℕ}

theorem GlobalTheory.PlaneSU.planeFacts_gram_apply (σ : E →ₐ[F] E) (J : Matrix (Fin M) (Fin M) E) (e₁ e₂ : Fin M → E)
    (k l : Fin 2) :
    (Formalism.UG.cT (σ : E →+* E) (planeA e₁ e₂) * J * planeA e₁ e₂) k l = hE σ J (![e₁, e₂] k) (![e₁, e₂] l) := by sorry
