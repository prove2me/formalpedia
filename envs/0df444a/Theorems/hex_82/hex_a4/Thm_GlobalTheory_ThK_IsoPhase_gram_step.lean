-- Prove2me | Theorems.hex_82.hex_a4.Thm_GlobalTheory_ThK_IsoPhase_gram_step
-- name    : GlobalTheory.ThK.IsoPhase.gram_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:13:49.256799+00:00
-- url     : https://prove2.me/theorems/82a41c09-a782-5780-9765-07e3abb8fc67
-- title:
--   Iso Phase: gram step
-- statement:
--   The Iso Phase construction uses the gram step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLinearHeightForm.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLinearHeightForm.lean#L52-L59

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLinearHeightForm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.IsoPhase
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.IsoPhase.gram_step (σ : E →ₐ[F] E) {d d₁ : ℕ} (J : Matrix (Fin d) (Fin d) E) (J₁ : Matrix (Fin d₁) (Fin d₁) E)
    (ι : Matrix (Fin d) (Fin d₁) E) (hg : ιᵀ * J * ι.map σ = J₁) (w : Fin d₁ → E) (y : Fin d₁ → AE F E) :
    incV F w ⬝ᵥ incM F J₁ *ᵥ (fun l => cA σ (y l)) =
      incV F (ι *ᵥ w) ⬝ᵥ incM F J *ᵥ (fun l => cA σ ((incM F ι *ᵥ y) l)) := by sorry
