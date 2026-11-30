-- Prove2me | Theorems.hex_b7.hex_f6.Thm_GlobalTheory_NormOneVol_norm_toMixed
-- name    : GlobalTheory.NormOneVol.norm_toMixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:58:42.999964+00:00
-- url     : https://prove2.me/theorems/b7f68250-72f7-5226-a4eb-e699027499f3
-- title:
--   Norm One Vol: norm to Mixed
-- statement:
--   The Norm One Vol construction uses the norm to Mixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlNormOneAdelicQuotientVolumeOneEqResidue.lean#L312-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlNormOneAdelicQuotientVolumeOneEqResidue.lean#L312-L318

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_68.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeOneEqResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.NormOneVol
variable (E : Type) [Field E] [NumberField E]
open NumberField.mixedEmbedding NumberField.InfinitePlace
variable {E}

theorem GlobalTheory.NormOneVol.norm_toMixed (hE : IsTotallyComplex E) (x : InfinitePlace E → Fin 1 → Fin 1 → ℂ) :
    mixedEmbedding.norm (toMixed E x) = detNorm E 1 x := by sorry
