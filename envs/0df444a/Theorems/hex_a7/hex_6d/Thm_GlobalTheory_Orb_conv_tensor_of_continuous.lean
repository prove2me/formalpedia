-- Prove2me | Theorems.hex_a7.hex_6d.Thm_GlobalTheory_Orb_conv_tensor_of_continuous
-- name    : GlobalTheory.Orb.conv_tensor_of_continuous
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:47:23.637297+00:00
-- url     : https://prove2.me/theorems/a76dfa06-aeed-5174-a97d-a782675c1525
-- title:
--   Orb: conv tensor of continuous
-- statement:
--   The Orb construction uses the conv tensor of continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralTensorOfIntegrable.lean#L81-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralTensorOfIntegrable.lean#L81-L97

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

theorem GlobalTheory.Orb.conv_tensor_of_continuous (hμ : IsRestrictedProd σ J L μa μf μ) (ha : ∀ w, Continuous (fa w))
    (hc : ∀ w, HasCompactSupport (fa w)) (ha' : ∀ w, Continuous (fa' w))
    (hf : IsFinFamily σ J L ff) (hf' : IsFinFamily σ J L ff') :
    (∀ y, Integrable (fun x => tensor σ J fa ff x * tensor σ J fa' ff' (x⁻¹ * y)) μ) ∧
      IsFinFamily σ J L (fun v => conv (μf v) (ff v) (ff' v)) ∧
      conv μ (tensor σ J fa ff) (tensor σ J fa' ff') =
        tensor σ J (fun w => conv (μa w) (fa w) (fa' w)) fun v => conv (μf v) (ff v) (ff' v) := by sorry
