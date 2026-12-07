-- Prove2me | Theorems.hex_87.hex_eb.Thm_P2M_GlobalTheory_ExpandSummX_summable_of_denom_decay__0a20006f2243
-- name    : P2M_GlobalTheory_ExpandSummX_summable_of_denom_decay__0a20006f2243
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:41:48.744296+00:00
-- url     : https://prove2.me/theorems/87ebc02b-c19e-5ca7-ac3f-0147f56f3ee7
-- title:
--   P2 M Global Theory Expand Summ X summable of denom decay  0a20006f2243: P2 M Global Theory Expand Summ X summable of denom decay  0a20006f2243
-- statement:
--   The P2 M Global Theory Expand Summ X summable of denom decay  0a20006f2243 construction uses the P2 M Global Theory Expand Summ X summable of denom decay  0a20006f2243 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedMixedModelEvaluation.lean#L18-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedMixedModelEvaluation.lean#L18-L68

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMixedEmbeddingNatMulLe
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_ba.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenRelationModelsMatrixSetStatement
import Definitions.hex_f2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEigenRelationSecondFormStatement
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedMixedModelEvaluation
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
open GlobalTheory GlobalTheory.ExpandSummX
open scoped Classical

theorem P2M_GlobalTheory_ExpandSummX_summable_of_denom_decay__0a20006f2243 (E : Type) [Field E] [NumberField E] (n : ℕ) :
    ∃ K : ℕ, ∀ (N : ℕ) (h : (Fin n → E) → ℂ), 1 ≤ N → (∀ ξ, h ξ ≠ 0 → ∀ i, ∃ o : 𝓞 E, (N : E) * ξ i = o) →
      ∀ C : ℝ, (∀ ξ, ‖h ξ‖ * (1 + ∑ i, ∑ w : InfinitePlace E, w (ξ i)) ^ K ≤ C) → Summable h := by sorry

alias «GlobalTheory».«ExpandSummX».«summable_of_denom_decay'» := P2M_GlobalTheory_ExpandSummX_summable_of_denom_decay__0a20006f2243
