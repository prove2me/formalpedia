-- Prove2me | Theorems.hex_c0.hex_40.Thm_GlobalTheory_ThK_LemF_stab_eq_unip_mul_levi_inf
-- name    : GlobalTheory.ThK.LemF.stab_eq_unip_mul_levi_inf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:42:44.175107+00:00
-- url     : https://prove2.me/theorems/c0407e25-aa6f-556f-b19b-da1c47a5566b
-- title:
--   Lem F: stab eq unip mul levi inf
-- statement:
--   The Lem F construction uses the stab eq unip mul levi inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanParabolicFixedDecomposition.lean#L107-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanParabolicFixedDecomposition.lean#L107-L217

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_22.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviLiftOfAdaptedPlane
import Definitions.hex_66.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSmallUnitary
import Definitions.hex_54.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanParabolicFixedDecomposition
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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF
open Matrix GlobalTheory.ThK.StabDec

theorem GlobalTheory.ThK.LemF.stab_eq_unip_mul_levi_inf : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n₁ : ℕ) (X : Spc F E (n₁ + 2)) (X₁ : Spc F E n₁) (H : Plane E (n₁ + 2) n₁) (i₀ i₁ r s r₁ s₁ : ℕ), B.IsGood σ →
    X.IsHerm σ B r s → X₁.IsHerm σ B r₁ s₁ → H.IsAdapted σ B X X₁ i₀ i₁ →
    ∀ p ∈ UAt σ X (evI F), mat p *ᵥ incV F H.x = incV F H.x →
    ∃ n ∈ unip σ X H, n ∈ UAt σ X (evI F) ∧ ∃ g₀ : UA σ X₁.J, g₀ ∈ UAt σ X₁ (evI F) ∧
      ∃ g' : UA σ X.J, IsLevi H 1 g₀ g' ∧ g' ∈ UAt σ X (evI F) ∧ p = n * g' := by sorry
