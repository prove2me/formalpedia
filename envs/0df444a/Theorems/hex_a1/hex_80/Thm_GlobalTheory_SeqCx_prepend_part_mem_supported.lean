-- Prove2me | Theorems.hex_a1.hex_80.Thm_GlobalTheory_SeqCx_prepend_part_mem_supported
-- name    : GlobalTheory.SeqCx.prepend_part_mem_supported
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:41:36.400463+00:00
-- url     : https://prove2.me/theorems/a1808125-2c94-5b31-adc1-05b04a4140d1
-- title:
--   Seq Cx: prepend part mem supported
-- statement:
--   The Seq Cx construction uses the prepend part mem supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SeqChainCycleRetractionOfLinkExact.lean#L50-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SeqChainCycleRetractionOfLinkExact.lean#L50-L66

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_f4.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainBoundaryPrefixChain
import Definitions.hex_2a.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainCycleRetractionOfLinkExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open Classical
noncomputable section
open GlobalTheory GlobalTheory.SeqCx

theorem GlobalTheory.SeqCx.prepend_part_mem_supported {V : Type} (τ : List V) {A B : Set (List V)}
    (h : ∀ w ∈ A, ∀ i < τ.length, τ.eraseIdx i ++ w ∈ B) {y : List V →₀ ℤ}
    (hy : y ∈ Finsupp.supported ℤ ℤ A) :
    (y.sum fun w a => a • Finsupp.mapDomain (fun σ => σ ++ w) (bd V (Finsupp.single τ 1)))
      ∈ Finsupp.supported ℤ ℤ B := by sorry
