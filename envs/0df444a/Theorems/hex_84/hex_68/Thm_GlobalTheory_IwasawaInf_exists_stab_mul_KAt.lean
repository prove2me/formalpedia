-- Prove2me | Theorems.hex_84.hex_68.Thm_GlobalTheory_IwasawaInf_exists_stab_mul_KAt
-- name    : GlobalTheory.IwasawaInf.exists_stab_mul_KAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T04:22:59.585165+00:00
-- url     : https://prove2.me/theorems/84686a02-6638-5397-8d6c-dec9d6fc1196
-- title:
--   Iwasawa Inf: exists stab mul KAt
-- statement:
--   The Iwasawa Inf construction uses the exists stab mul KAt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLineStabilizerDecomposition.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLineStabilizerDecomposition.lean#L14-L24

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_8b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLineStab
import Definitions.hex_a0.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFunctionStabilizerIntegral
import Definitions.hex_ec.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLineStabilizerDecomposition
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
open GlobalTheory GlobalTheory.IwasawaInf

theorem GlobalTheory.IwasawaInf.exists_stab_mul_KAt : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (n₁ : ℕ) (X : Spc F E (n₁ + 2)) (X₁ : Spc F E n₁) (H : Plane E (n₁ + 2) n₁) (i₀ i₁ r s : ℕ),
    B.IsGood σ → X.IsHerm σ B r s → H.IsAdapted σ B X X₁ i₀ i₁ → ∀ K : Subgroup (UA σ X.J), IsStab B K →
    ∀ g ∈ UAt σ X (evI F), ∃ p ∈ UAt σ X (evI F), (∃ t : (AE F E)ˣ, mat p *ᵥ incV F H.x = t.1 • incV F H.x) ∧
      ∃ k ∈ KAt K (evI F), g = p * k := by sorry
