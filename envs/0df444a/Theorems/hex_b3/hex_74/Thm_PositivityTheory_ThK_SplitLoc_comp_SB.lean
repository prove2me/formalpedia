-- Prove2me | Theorems.hex_b3.hex_74.Thm_PositivityTheory_ThK_SplitLoc_comp_SB
-- name    : PositivityTheory.ThK.SplitLoc.comp_SB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:11:52.969572+00:00
-- url     : https://prove2.me/theorems/b37419aa-c51d-5847-8a34-5dfe7fcad47b
-- title:
--   Split Loc: comp SB
-- statement:
--   The Split Loc construction uses the comp SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsUpperProjectionInverseTranspose.lean#L343-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsUpperProjectionInverseTranspose.lean#L343-L350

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
variable {n D : Type} [Fintype n] [DecidableEq n] [Fintype D] [DecidableEq D]
omit [DecidableEq D]

theorem PositivityTheory.ThK.SplitLoc.comp_SB {X : Matrix n D k} {R : Matrix D n k} (hR : X * R = 1) {Φ : Matrix n D k → ℂ}
    (hΦ : Φ ∈ SB (Matrix n D k)) : (fun g : Matrix n n k => Φ (g * X)) ∈ SB (Matrix n n k) := by sorry
