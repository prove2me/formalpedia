-- Prove2me | Theorems.hex_be.hex_c4.Thm_PositivityTheory_ThKG_Std_ind_ne
-- name    : PositivityTheory.ThKG.Std.ind_ne
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:51:53.173462+00:00
-- url     : https://prove2.me/theorems/bec426a4-549a-4708-a8fa-0f730cada2c6
-- title:
--   Std: ind ne
-- statement:
--   The Std construction uses the ind ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/ContinuousCut.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/ContinuousCut.lean#L50-L51

import Definitions.hex_73.hex_29.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_EvlLoc
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_2e.hex_ab.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_ContinuousCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix MeasureTheory ValuativeRel Topology GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open scoped Pointwise
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Std
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem PositivityTheory.ThKG.Std.ind_ne {c x : k} (h : ind c x ≠ 0) : valuation k x ≤ valuation k c := by sorry
