-- Prove2me | Theorems.hex_5b.hex_75.Thm_GlobalTheory_LeviMulAdapted_levi_mul
-- name    : GlobalTheory.LeviMulAdapted.levi_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:47:42.284408+00:00
-- url     : https://prove2.me/theorems/5b756dfb-f682-5ea0-9273-a8bec7db8276
-- title:
--   Levi Mul Adapted: levi mul
-- statement:
--   The Levi Mul Adapted construction uses the levi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviElementCompositionRule.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviElementCompositionRule.lean#L12-L24

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_38.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementUniqueBis
import Definitions.hex_d7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementCompositionRule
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviMulAdapted

theorem GlobalTheory.LeviMulAdapted.levi_mul : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n₁ : ℕ) (X : Spc F E (n₁ + 2)) (X₁ : Spc F E n₁) (H : Plane E (n₁ + 2) n₁) (i₀ i₁ r s r₁ s₁ : ℕ), B.IsGood σ →
    X.IsHerm σ B r s → X₁.IsHerm σ B r₁ s₁ → H.IsAdapted σ B X X₁ i₀ i₁ → ∀ (t u : (AE F E)ˣ) (a c d : UA σ X.J),
    IsLevi (W₁ := X₁) H t 1 a → IsLevi (W₁ := X₁) H u 1 c → IsLevi (W₁ := X₁) H (t * u) 1 d → a * c = d := by sorry
