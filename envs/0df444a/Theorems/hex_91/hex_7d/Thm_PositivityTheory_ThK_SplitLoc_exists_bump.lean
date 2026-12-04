-- Prove2me | Theorems.hex_91.hex_7d.Thm_PositivityTheory_ThK_SplitLoc_exists_bump
-- name    : PositivityTheory.ThK.SplitLoc.exists_bump
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:08:38.583563+00:00
-- url     : https://prove2.me/theorems/917d0752-4cc6-55b1-ae6a-c3291cc32ed0
-- title:
--   Split Loc: exists bump
-- statement:
--   The Split Loc construction uses the exists bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsUpperProjectionInverseTranspose.lean#L454-L491
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsUpperProjectionInverseTranspose.lean#L454-L491

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableZetaIntegrand
import Definitions.hex_70.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyConstantExtensionByZero
import Definitions.hex_fb.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsUpperProjectionInverseTranspose
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
variable [MeasurableSpace k] [BorelSpace k]
omit [DecidableEq D]

theorem PositivityTheory.ThK.SplitLoc.exists_bump (μ : Measure (GL n k)) [μ.IsHaarMeasure] {ϖ : kˣ} {e : ℕ} {ν : kˣ →* ℂˣ} (he : CondLE ϖ e ν) (z : ℂ)
    {X : Matrix n D k} {R : Matrix D n k} (hR : X * R = 1) :
    ∃ Φ ∈ SB (Matrix n D k), (∀ g, g ∉ KO k n → zint ν z (fun g => Φ (g * X)) g = 0) ∧
      ∫ g, zint ν z (fun g => Φ (g * X)) g ∂μ ≠ 0 := by sorry
