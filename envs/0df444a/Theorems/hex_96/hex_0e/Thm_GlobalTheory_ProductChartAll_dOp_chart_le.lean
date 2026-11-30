-- Prove2me | Theorems.hex_96.hex_0e.Thm_GlobalTheory_ProductChartAll_dOp_chart_le
-- name    : GlobalTheory.ProductChartAll.dOp_chart_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:46:48.285847+00:00
-- url     : https://prove2.me/theorems/960e0ef9-210f-560c-8136-b1dc543cc305
-- title:
--   Product Chart All: d Op chart le
-- statement:
--   The Product Chart All construction uses the d Op chart le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralProductExpChartAllRealPlacesLe.lean#L50-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralProductExpChartAllRealPlacesLe.lean#L50-L122

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset
import Definitions.hex_70.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralProductExpChartAllRealPlacesLe
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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
open scoped Matrix.Norms.Frobenius

theorem GlobalTheory.ProductChartAll.dOp_chart_le {n : ℕ} {ε : Fin n → Bool} {s : ℝ} {E : Fin (n ^ 2) → Matrix (Fin n) (Fin n) ℂ}
    (hE : ∀ i j, ((E i * (E j)ᴴ).trace).re = if i = j then 1 else 0) (hs : 0 ≤ s)
    (hn : Real.exp (2 * n ^ 2 * s) ≤ 2) (a a' : UJ ε) (t t' : Fin (n ^ 2) → ℝ)
    (ht : ∀ i, |t i| ≤ s) (ht' : ∀ i, |t' i| ≤ s)
    (ha : uMat a = (List.ofFn fun i => NormedSpace.exp ((t i : ℂ) • E i)).prod)
    (ha' : uMat a' = (List.ofFn fun i => NormedSpace.exp ((t' i : ℂ) • E i)).prod) :
    dOp (uMat (a * a'⁻¹)) ≤ Real.log 2 := by sorry
