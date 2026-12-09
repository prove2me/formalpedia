-- Prove2me | Theorems.hex_b8.hex_51.Thm_GlobalTheory_IwasawaKAvgInt_kInt_right_inv_of_integrable
-- name    : GlobalTheory.IwasawaKAvgInt.kInt_right_inv_of_integrable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T07:07:25.451739+00:00
-- url     : https://prove2.me/theorems/b851db6a-44b7-5fd4-a820-98065fd75bf2
-- title:
--   Iwasawa KAvg Int: k Int right inv of integrable
-- statement:
--   The Iwasawa KAvg Int construction uses the k Int right inv of integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerArchimedeanIntegralUnfold.lean#L27-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerArchimedeanIntegralUnfold.lean#L27-L62

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_8b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLineStab
import Definitions.hex_56.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaHaarIntegralFormulaStatement
import Definitions.hex_e5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarUnitaryRightInvariantStatement
import Definitions.hex_cb.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLineStabilizerDecompositionStatement
import Definitions.hex_d9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedLineStabilizerStatement
import Definitions.hex_fa.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOpenCompactAtInfinityStatement
import Definitions.hex_b6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerModulusHaarStatement
import Definitions.hex_84.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerArchimedeanIntegralUnfold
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.IwasawaKAvgInt
open GlobalTheory GlobalTheory.IwasawaKAvgInt

theorem GlobalTheory.IwasawaKAvgInt.kInt_right_inv_of_integrable : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n₁ : ℕ) (X : Spc F E (n₁ + 2)) (X₁ : Spc F E n₁) (H : Plane E (n₁ + 2) n₁) (i₀ i₁ r s : ℕ), B.IsGood σ →
    X.IsHerm σ B r s → H.IsAdapted σ B X X₁ i₀ i₁ → ∀ K : Subgroup (UA σ X.J), IsStab B K →
    ∀ μK : Measure (KAt K (evI F)), μK.IsHaarMeasure → ∀ Ψ : UA σ X.J → ℂ,
    (∀ g ∈ UAt σ X (evI F), Integrable (fun k : KAt K (evI F) => Ψ (k.1 * g)) μK) →
    (∀ p ∈ UAt σ X (evI F), ∀ g ∈ UAt σ X (evI F), ∀ t : (AE F E)ˣ, mat p *ᵥ incV F H.x = t.1 • incV F H.x →
      Ψ (p * g) = (((absE F E t : ℝ) ^ (n₁ + 1) : ℝ) : ℂ) * Ψ g) →
    ∀ g ∈ UAt σ X (evI F), ∫ k, Ψ (k.1 * g) ∂μK = ∫ k, Ψ k.1 ∂μK := by sorry
