-- Prove2me | Theorems.hex_ca.hex_26.Thm_GlobalTheory_T_doubling_pair_stabiliser_integral
-- name    : GlobalTheory.T.doubling_pair_stabiliser_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:29:08.796794+00:00
-- url     : https://prove2.me/theorems/ca26deaa-2bde-5d90-8153-0914620a4a60
-- title:
--   T: doubling pair stabiliser integral
-- statement:
--   The T construction uses the doubling pair stabiliser integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairStabiliserIntegralStatement.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairStabiliserIntegralStatement.lean#L16-L23

import Mathlib
import Definitions.hex_7e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairStabiliserIntegral
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairStabiliserIntegralStatement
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
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
open GlobalTheory.DblDatum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.doubling_pair_stabiliser_integral : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (n d : ℕ) (Xs : Spc F E n) (W : Spc F E d) (M : Model σ Xs W) (χX χW : Chr F E) (om : Rep σ Xs W) (r s' r₁ s₁ : ℕ),
    IsPair B M χX χW om r s' r₁ s₁ →
    ∀ W₂ : Spc F E (d + d), W₂.J = dblGram finSumFinEquiv W.J → W₂.L = sumLat finSumFinEquiv W.L W.L →
    ∀ K₂ : Subgroup (UA σ W₂.J), IsStab B K₂ → ∀ N ∈ 𝓝 (1 : UA σ W₂.J),
      ∃ s : Finset (UA σ W₂.J), (∀ k ∈ s, k ∈ K₂ ∧ k ∈ UAt σ W₂ (sndA F)) ∧
        ∀ f ∈ K₂, f ∈ UAt σ W₂ (sndA F) → ∃ k ∈ s, k⁻¹ * f ∈ N ∧ k⁻¹ * f ∈ UAt σ W₂ (sndA F) := by sorry
