-- Prove2me | Theorems.hex_64.hex_fd.Thm_GlobalTheory_ExpandSummPair_decay
-- name    : GlobalTheory.ExpandSummPair.decay
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:49:13.428433+00:00
-- url     : https://prove2.me/theorems/64fd41cc-ff47-5b26-99ae-0be7a29b6a69
-- title:
--   Expand Summ Pair: decay
-- statement:
--   The Expand Summ Pair construction uses the decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlanePairDecomposition.lean#L179-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlanePairDecomposition.lean#L179-L199

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapIntertwines
import Definitions.hex_45.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFiniteApproximation
import Definitions.hex_48.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenRelationModelsMatrixSet
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualUniformDenominator
import Definitions.hex_4e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerFixesScaledLattice
import Definitions.hex_59.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMixedEmbeddingNatMulLe
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedMixedModelEvaluation
import Definitions.hex_1e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlanePairDecomposition
import Theorems.hex_b0.hex_bf.Thm_GlobalTheory_DiffDecay_Tame_decay
import Theorems.hex_53.hex_06.Thm_GlobalTheory_Grow_RapidDec_decay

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
open GlobalTheory GlobalTheory.ExpandSummPair
open GlobalTheory.ExpandXDenom GlobalTheory.IsoXArchDecay GlobalTheory.HeisSchA GlobalTheory.Published.Metaplectic GlobalTheory.DiffDecay GlobalTheory.XTermDecay

theorem GlobalTheory.ExpandSummPair.decay {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} (B : Base F E)
    {n d₁ n₁ : ℕ} {X : Spc F E n} {W₁ : Spc F E d₁} {X₁ : Spc F E n₁} (M₁ : Model σ X W₁) (M₂ : Model σ X₁ W₁)
    (H : Plane E n n₁) (e' : Fn F n d₁ →ₗ[ℂ] Fn F n₁ d₁) (hM₁ : M₁.IsGood B.ψ) (hM₂ : M₂.IsGood B.ψ)
    (hev : IsEv B M₁ M₂ H.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} e') (hB : B.IsGood σ)
    (hsp : ∃ r s r' s' : ℕ, X.IsHerm σ B r s ∧ W₁.IsSkew σ B r' s') (hxy0 : form σ X.J H.x H.y = 1)
    (φ : Fn F n d₁) (hφ : φ ∈ schA F (Fin n × Fin d₁)) (N K : ℕ) (hN : 1 ≤ N) :
    ∃ C : ℝ, ∀ w : Fin d₁ → E, (∀ i, ∃ o : 𝓞 E, (N : E) * w i = o) →
      ‖thetaSum F (e' (M₁.co.rho B.ψ (Matrix.vecMulVec (incV F H.y) (incV F w)) φ))‖ *
        (1 + ∑ i, ∑ v : InfinitePlace E, v (w i)) ^ K ≤ C := by sorry
