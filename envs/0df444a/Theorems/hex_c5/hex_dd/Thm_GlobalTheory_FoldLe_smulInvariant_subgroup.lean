-- Prove2me | Theorems.hex_c5.hex_dd.Thm_GlobalTheory_FoldLe_smulInvariant_subgroup
-- name    : GlobalTheory.FoldLe.smulInvariant_subgroup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:57:06.760912+00:00
-- url     : https://prove2.me/theorems/c5dd6d24-006b-4dc1-9c45-ab570f3e0e5b
-- title:
--   Fold Le: smul Invariant subgroup
-- statement:
--   The Fold Le construction uses the smul Invariant subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingFundamentalDomainIntegral.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingFundamentalDomainIntegral.lean#L50-L55

import Mathlib
import Definitions.hex_eb.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFundamentalDomainIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.FoldLe

theorem GlobalTheory.FoldLe.smulInvariant_subgroup {X : Type} [Group X] [MeasurableSpace X] (H : Subgroup X)
    (μ : Measure X) [μ.IsMulLeftInvariant] (hmul : ∀ g : X, Measurable (g * ·)) :
    SMulInvariantMeasure H X μ := by sorry
