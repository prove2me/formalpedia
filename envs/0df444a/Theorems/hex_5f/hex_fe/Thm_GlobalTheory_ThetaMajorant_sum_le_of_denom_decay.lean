-- Prove2me | Theorems.hex_5f.hex_fe.Thm_GlobalTheory_ThetaMajorant_sum_le_of_denom_decay
-- name    : GlobalTheory.ThetaMajorant.sum_le_of_denom_decay
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:21:48.116618+00:00
-- url     : https://prove2.me/theorems/5ffed35f-5f74-5010-997c-4db189f34323
-- title:
--   Theta Majorant: sum le of denom decay
-- statement:
--   The Theta Majorant construction uses the sum le of denom decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedEvaluationGoodModel.lean#L16-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedEvaluationGoodModel.lean#L16-L82

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMixedEmbeddingNatMulLe
import Definitions.hex_2f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedHermitianModelsEigenExistsStatement
import Definitions.hex_b0.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSkewModelEigenTransferStatement
import Definitions.hex_5f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationGoodModel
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
open scoped Classical
open GlobalTheory GlobalTheory.ThetaMajorant

theorem GlobalTheory.ThetaMajorant.sum_le_of_denom_decay (E : Type) [Field E] [NumberField E] (n : ℕ) :
    ∃ K : ℕ, ∀ N : ℕ, 1 ≤ N → ∃ A : ℝ, 0 ≤ A ∧ ∀ (h : (Fin n → E) → ℂ),
      (∀ ξ, h ξ ≠ 0 → ∀ i, ∃ o : 𝓞 E, (N : E) * ξ i = o) →
      ∀ C : ℝ, (∀ ξ, (∀ i, ∃ o : 𝓞 E, (N : E) * ξ i = o) → ‖h ξ‖ * (1 + ∑ i, ∑ w : InfinitePlace E, w (ξ i)) ^ K ≤ C) →
      ∀ S : Finset (Fin n → E), ∑ ξ ∈ S, ‖h ξ‖ ≤ A * C := by sorry
