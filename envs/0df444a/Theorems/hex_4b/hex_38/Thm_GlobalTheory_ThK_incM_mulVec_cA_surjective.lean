-- Prove2me | Theorems.hex_4b.hex_38.Thm_GlobalTheory_ThK_incM_mulVec_cA_surjective
-- name    : GlobalTheory.ThK.incM_mulVec_cA_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:12:52.377573+00:00
-- url     : https://prove2.me/theorems/4b383f5d-2b15-52f0-9045-596cdb484ce0
-- title:
--   Th K: inc M mul Vec c A surjective
-- statement:
--   The Th K construction uses the inc M mul Vec c A surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormSurjectiveAdelic.lean#L30-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormSurjectiveAdelic.lean#L30-L60

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormSurjectiveAdelic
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
open GlobalTheory GlobalTheory.ThK

theorem GlobalTheory.ThK.incM_mulVec_cA_surjective (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E) (n r s : ℕ) (X : Spc F E n) :
    B.IsGood σ → X.IsHerm σ B r s → ∀ z : Fin n → AE F E, ∃ y : Fin n → AE F E,
      (incM F X.J *ᵥ fun k => cA σ (y k)) = z := by sorry
