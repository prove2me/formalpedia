-- Prove2me | Theorems.hex_c0.hex_60.Thm_P2M_PositivityTheory_ThK_SplitLoc_pRam__ne_zero_c6d211ba8a20
-- name    : P2M_PositivityTheory_ThK_SplitLoc_pRam__ne_zero_c6d211ba8a20
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:11:20.658611+00:00
-- url     : https://prove2.me/theorems/c06079dc-d1c3-5b13-9b31-6c71e7d6fa9c
-- title:
--   P2 M Positivity Theory Th K Split Loc p Ram  ne zero c6d211ba8a20: P2 M Positivity Theory Th K Split Loc p Ram  ne zero c6d211ba8a20
-- statement:
--   The P2 M Positivity Theory Th K Split Loc p Ram  ne zero c6d211ba8a20 construction uses the P2 M Positivity Theory Th K Split Loc p Ram  ne zero c6d211ba8a20 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsUpperProjectionInverseTranspose.lean#L703-L708
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsUpperProjectionInverseTranspose.lean#L703-L708

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableZetaIntegrand
import Definitions.hex_70.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyConstantExtensionByZero
import Definitions.hex_fb.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsUpperProjectionInverseTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.GLDoubling
open GlobalTheory.IwahoriInj (Deep)
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
attribute [local instance 10000] GlobalTheory.SplitWeil.matrixMeasurableSpace
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k] {a a' : ℕ} {ϖ : kˣ} {α β ν : kˣ →* ℂˣ}

theorem P2M_PositivityTheory_ThK_SplitLoc_pRam__ne_zero_c6d211ba8a20 (H : HidaSetting a a' ϖ α β ν) : ∃ Ψ ∈ SB _, pRam' a a' ν α Ψ ≠ 0 := by sorry

alias «PositivityTheory».«ThK».«SplitLoc».«pRam'_ne_zero» := P2M_PositivityTheory_ThK_SplitLoc_pRam__ne_zero_c6d211ba8a20
