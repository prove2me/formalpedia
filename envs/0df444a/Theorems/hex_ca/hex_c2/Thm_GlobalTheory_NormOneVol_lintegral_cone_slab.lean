-- Prove2me | Theorems.hex_ca.hex_c2.Thm_GlobalTheory_NormOneVol_lintegral_cone_slab
-- name    : GlobalTheory.NormOneVol.lintegral_cone_slab
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:59:49.385247+00:00
-- url     : https://prove2.me/theorems/cac208c4-9f3e-52e8-ad6e-f15552979e1c
-- title:
--   Norm One Vol: lintegral cone slab
-- statement:
--   The Norm One Vol construction uses the lintegral cone slab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlNormOneAdelicQuotientVolumeOneEqResidue.lean#L99-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlNormOneAdelicQuotientVolumeOneEqResidue.lean#L99-L142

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
open scoped Classical

theorem GlobalTheory.NormOneVol.lintegral_cone_slab (K : Type) [Field K] [NumberField K] :
    ∫⁻ x in fundamentalCone K ∩ {x | 1 ≤ mixedEmbedding.norm x ∧ mixedEmbedding.norm x < Real.exp 1},
      ENNReal.ofReal (mixedEmbedding.norm x)⁻¹ = volume (normLeOne K) := by sorry
