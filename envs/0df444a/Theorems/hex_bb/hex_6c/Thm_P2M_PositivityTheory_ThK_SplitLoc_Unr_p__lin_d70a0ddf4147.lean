-- Prove2me | Theorems.hex_bb.hex_6c.Thm_P2M_PositivityTheory_ThK_SplitLoc_Unr_p__lin_d70a0ddf4147
-- name    : P2M_PositivityTheory_ThK_SplitLoc_Unr_p__lin_d70a0ddf4147
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T05:11:52.750852+00:00
-- url     : https://prove2.me/theorems/bb6c0b0d-4f81-58f2-af55-eecb2cb284ab
-- title:
--   P2 M Positivity Theory Th K Split Loc Unr p  lin d70a0ddf4147: P2 M Positivity Theory Th K Split Loc Unr p  lin d70a0ddf4147
-- statement:
--   The P2 M Positivity Theory Th K Split Loc Unr p  lin d70a0ddf4147 construction uses the P2 M Positivity Theory Th K Split Loc Unr p  lin d70a0ddf4147 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/UpperProjectionInverseTransposeRightInverse.lean#L1240-L1248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/UpperProjectionInverseTransposeRightInverse.lean#L1240-L1248

import Definitions.hex_ac.hex_1c.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitLoc
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_9e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PowDvdOfHermMatEq
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_d7.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLeOfCompleteHomogeneousLe
import Definitions.hex_22.hex_0b.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_UpperProjectionInverseTransposeRightInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped NNReal ENNReal Pointwise
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc PositivityTheory.ThK.SplitLoc.Unr
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.SmGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k] {a a' : ℕ} {ϖ : kˣ} {α β ν : kˣ →* ℂˣ}

theorem P2M_PositivityTheory_ThK_SplitLoc_Unr_p__lin_d70a0ddf4147 (hS : HidaSetting a a' ϖ α β ν) (hν : IsUnram ν) : ∀ Ψ ∈ SB _, ∀ Ψ₁ ∈ SB _, ∀ c : ℂ,
    pUnr' a a' ϖ ν α (Ψ + c • Ψ₁) = pUnr' a a' ϖ ν α Ψ + c • pUnr' a a' ϖ ν α Ψ₁ := by sorry

alias «PositivityTheory».«ThK».«SplitLoc».«Unr».«p'_lin» := P2M_PositivityTheory_ThK_SplitLoc_Unr_p__lin_d70a0ddf4147
