-- Prove2me | Theorems.hex_91.hex_a5.Thm_GlobalTheory_ExpandSumm_summable_of_denom_decay
-- name    : GlobalTheory.ExpandSumm.summable_of_denom_decay
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:51:35.579784+00:00
-- url     : https://prove2.me/theorems/91a59d58-5273-5fd0-934a-5d00968828ec
-- title:
--   Expand Summ: summable of denom decay
-- statement:
--   The Expand Summ construction uses the summable of denom decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvaluationMapAdaptedPlaneEquivariant.lean#L18-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvaluationMapAdaptedPlaneEquivariant.lean#L18-L68

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMixedEmbeddingNatMulLe
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_43.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalMapExistsScalarFactorStatement
import Definitions.hex_69.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalMapExistsScalarFactorAltBis
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneEquivariant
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
open GlobalTheory GlobalTheory.ExpandSumm
open scoped Classical

theorem GlobalTheory.ExpandSumm.summable_of_denom_decay (E : Type) [Field E] [NumberField E] (n : ℕ) :
    ∃ K : ℕ, ∀ (N : ℕ) (h : (Fin n → E) → ℂ), 1 ≤ N → (∀ ξ, h ξ ≠ 0 → ∀ i, ∃ o : 𝓞 E, (N : E) * ξ i = o) →
      ∀ C : ℝ, (∀ ξ, ‖h ξ‖ * (1 + ∑ i, ∑ w : InfinitePlace E, w (ξ i)) ^ K ≤ C) → Summable h := by sorry
