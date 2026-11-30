-- Prove2me | Theorems.hex_59.hex_1d.Thm_GlobalTheory_NormOneVol_volume_cone_le
-- name    : GlobalTheory.NormOneVol.volume_cone_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:58:44.387165+00:00
-- url     : https://prove2.me/theorems/591d9c5d-c40a-55d4-9c6c-11396dc44d0b
-- title:
--   Norm One Vol: volume cone le
-- statement:
--   The Norm One Vol construction uses the volume cone le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlNormOneAdelicQuotientVolumeOneEqResidue.lean#L75-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlNormOneAdelicQuotientVolumeOneEqResidue.lean#L75-L95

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
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open scoped Pointwise Classical

theorem GlobalTheory.NormOneVol.volume_cone_le (K : Type) [Field K] [NumberField K] (s : ℝ) :
    volume (fundamentalCone K ∩ {x | mixedEmbedding.norm x ≤ s}) =
      volume (normLeOne K) * ENNReal.ofReal s := by sorry
