-- Prove2me | Theorems.hex_83.hex_eb.Thm_GlobalTheory_Orb_tensor_mul_translate
-- name    : GlobalTheory.Orb.tensor_mul_translate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:45:57.632744+00:00
-- url     : https://prove2.me/theorems/83eb3c86-528f-578c-bf13-e4d369ff7487
-- title:
--   Orb: tensor mul translate
-- statement:
--   The Orb construction uses the tensor mul translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralTensorOfIntegrable.lean#L69-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralTensorOfIntegrable.lean#L69-L79

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_3e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralTensorOfIntegrable
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.SplitWeil NumberField IsDedekindDomain
open GlobalTheory.AutomorphicL2Unitary (conv)
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)}
  [Submodule.IsLattice E L] {μa : ∀ w, Measure (GArch σ J w)} {μf : ∀ v, Measure (GLoc σ J v)}
  {μ : Measure (GAd σ J)} {fa fa' : ∀ w, GArch σ J w → ℂ} {ff ff' : ∀ v, GLoc σ J v → ℂ}

theorem GlobalTheory.Orb.tensor_mul_translate (hf : IsFinFamily σ J L ff) (hf' : IsFinFamily σ J L ff') (y : GAd σ J) :
    (fun x => tensor σ J fa ff x * tensor σ J fa' ff' (x⁻¹ * y)) =
      tensor σ J (fun w x => fa w x * fa' w (x⁻¹ * projArch σ J w y))
        fun v x => ff v x * ff' v (x⁻¹ * proj σ J v y) := by sorry
