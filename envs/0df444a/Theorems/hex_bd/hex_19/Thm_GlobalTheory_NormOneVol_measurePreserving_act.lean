-- Prove2me | Theorems.hex_bd.hex_19.Thm_GlobalTheory_NormOneVol_measurePreserving_act
-- name    : GlobalTheory.NormOneVol.measurePreserving_act
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:59:49.415891+00:00
-- url     : https://prove2.me/theorems/bd19cbdb-b48c-5782-bd40-0833bfaabad8
-- title:
--   Norm One Vol: measure Preserving act
-- statement:
--   The Norm One Vol construction uses the measure Preserving act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlNormOneAdelicQuotientVolumeOneEqResidue.lean#L339-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlNormOneAdelicQuotientVolumeOneEqResidue.lean#L339-L361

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

theorem GlobalTheory.NormOneVol.measurePreserving_act (hE : IsTotallyComplex E) (u : (𝓞 E)ˣ) :
    MeasurePreserving (act E u) volume volume := by sorry
