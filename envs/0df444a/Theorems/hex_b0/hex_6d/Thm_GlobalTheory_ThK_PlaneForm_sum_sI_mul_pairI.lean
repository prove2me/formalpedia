-- Prove2me | Theorems.hex_b0.hex_6d.Thm_GlobalTheory_ThK_PlaneForm_sum_sI_mul_pairI
-- name    : GlobalTheory.ThK.PlaneForm.sum_sI_mul_pairI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:14:00.240794+00:00
-- url     : https://prove2.me/theorems/b06d8c1b-13e2-56f4-8680-bcc790127a9a
-- title:
--   Plane Form: sum s I mul pair I
-- statement:
--   The Plane Form construction uses the sum s I mul pair I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformSymplectic.lean#L55-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformSymplectic.lean#L55-L69

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_92.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformSymplectic
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneForm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.PlaneForm.sum_sI_mul_pairI (σ : E →ₐ[F] E) {n d n₁ d₁ : ℕ} (X : Spc F E n) (W : Spc F E d) (X₁ : Spc F E n₁) (W₁ : Spc F E d₁)
    (H : Plane E n n₁) (H' : Plane E d d₁)
    (hGX : planeGram σ X.J H = Matrix.fromBlocks X₁.J 0 0 !![0, 1; 1, 0])
    (hGW : planeGram σ W.J H' = Matrix.fromBlocks W₁.J 0 0 !![0, 1; -1, 0]) (w w' : Matrix (Fin n) (Fin d) (AE F E)) :
    ∑ k, sI H H' w k * pairI σ X W H H' w' k =
      -((∑ j, ∑ l, coefLin H H' w (.inr 1) j * incM F (planeGram σ W.J H') j l * cA σ (coefLin H H' w' (.inr 0) l)) -
        ∑ i, ∑ k, coefLin H H' w (.inl i) (.inr 1) * incM F X₁.J i k * cA σ (coefLin H H' w' (.inl k) (.inr 0))) := by sorry
