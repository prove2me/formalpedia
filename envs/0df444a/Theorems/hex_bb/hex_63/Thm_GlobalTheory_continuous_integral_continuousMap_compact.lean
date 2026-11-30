-- Prove2me | Theorems.hex_bb.hex_63.Thm_GlobalTheory_continuous_integral_continuousMap_compact
-- name    : GlobalTheory.continuous_integral_continuousMap_compact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:56.106105+00:00
-- url     : https://prove2.me/theorems/bb63654c-b0c6-4a07-b49a-f16a33d7e2a4
-- title:
--   Global Theory: continuous integral continuous Map compact
-- statement:
--   The Global Theory construction uses the continuous integral continuous Map compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StoneWeierstrassFiniteRep.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StoneWeierstrassFiniteRep.lean#L7-L17

import Mathlib
import Definitions.hex_fb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneWeierstrassFiniteRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.continuous_integral_continuousMap_compact {K : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ : Measure K) [IsProbabilityMeasure μ] :
    Continuous (fun F : C(K, ℂ) => ∫ q, F q ∂μ) := by sorry
