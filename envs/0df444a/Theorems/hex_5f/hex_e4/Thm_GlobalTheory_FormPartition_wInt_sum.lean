-- Prove2me | Theorems.hex_5f.hex_e4.Thm_GlobalTheory_FormPartition_wInt_sum
-- name    : GlobalTheory.FormPartition.wInt_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:08:20.515638+00:00
-- url     : https://prove2.me/theorems/5fe43c99-8290-5456-b0f5-dc86f93a34ea
-- title:
--   Form Partition: w Int sum
-- statement:
--   The Form Partition construction uses the w Int sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartitionAndAdditivity.lean#L278-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartitionAndAdditivity.lean#L278-L290

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_b0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GluedChartDensityMeasureAddOfCompatibleOn
import Definitions.hex_f8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityPullbackEqNormSqDetMul
import Definitions.hex_69.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueMeasUnivNeTopOfCompact
import Definitions.hex_f9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormMul
import Definitions.hex_72.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSmoothPartitionUnityHolAtlas
import Definitions.hex_7f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartOverProperClosedEqZero
import Definitions.hex_f7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartitionAndAdditivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ENNReal ContDiff
open GlobalTheory.CxForm GlobalTheory.ChartGlue GlobalTheory.LineForm
open GlobalTheory GlobalTheory.FormPartition
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
variable [MeasurableSpace M] [BorelSpace M]
variable [SecondCountableTopology M]

theorem GlobalTheory.FormPartition.wInt_sum {κ : Type*} (s : Finset κ) {g : M → ℝ} {α : κ → A.Fld} (hα : ∀ j ∈ s, A.IsForm (α j))
    (hg : ∀ j ∈ s, ∀ ε : ℤˣ, Integrable g (A.part (α j) ε)) :
    (∀ ε : ℤˣ, Integrable g (A.part (∑ j ∈ s, α j) ε)) ∧ wInt A g (∑ j ∈ s, α j) = ∑ j ∈ s, wInt A g (α j) := by sorry
