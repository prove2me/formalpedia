-- Prove2me | Theorems.hex_5e.hex_27.Thm_GlobalTheory_ProductChartAll_le_smul_pi
-- name    : GlobalTheory.ProductChartAll.le_smul_pi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:46:53.969932+00:00
-- url     : https://prove2.me/theorems/5e2765dc-c850-51eb-90f4-7429a25aae3e
-- title:
--   Product Chart All: le smul pi
-- statement:
--   The Product Chart All construction uses the le smul pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralProductExpChartAllRealPlacesLe.lean#L13-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralProductExpChartAllRealPlacesLe.lean#L13-L40

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset
import Definitions.hex_70.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralProductExpChartAllRealPlacesLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.ProductChartAll
open scoped ENNReal

theorem GlobalTheory.ProductChartAll.le_smul_pi {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, MeasurableSpace (α i)]
    (ν : Measure (∀ i, α i)) (μ : ∀ i, Measure (α i)) {K : ℝ≥0∞} (h0 : K ≠ 0) (h1 : K ≠ ⊤)
    (h : ∀ s : ∀ i, Set (α i), (∀ i, MeasurableSet (s i)) →
      ν (Set.pi Set.univ s) ≤ K * ∏ i, μ i (s i)) :
    ν ≤ K • Measure.pi μ := by sorry
