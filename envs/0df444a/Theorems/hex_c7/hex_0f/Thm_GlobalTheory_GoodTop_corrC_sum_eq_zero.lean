-- Prove2me | Theorems.hex_c7.hex_0f.Thm_GlobalTheory_GoodTop_corrC_sum_eq_zero
-- name    : GlobalTheory.GoodTop.corrC_sum_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:37:18.410975+00:00
-- url     : https://prove2.me/theorems/c70f314d-346b-5718-b948-883910f5e5f1
-- title:
--   Good Top: corr C sum eq zero
-- statement:
--   The Good Top construction uses the corr C sum eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumTransgressionTopCoeffComplexPartitionOfUnityE.lean#L10-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumTransgressionTopCoeffComplexPartitionOfUnityE.lean#L10-L41

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_19.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffSlotLinearStatement
import Definitions.hex_a7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTransgressionTopCoeffComplexPartitionOfUnityE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.corrC_sum_eq_zero : ∀ {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] {ι : Type} [Fintype ι]
    (ρ : ι → V n → ℝ) (G₀ G₁ : V n → Matrix r r ℂ) (v : V n), (∀ i, DifferentiableAt ℝ (ρ i) v) →
    (∀ x, ∑ i, ρ i x = 1) → ∑ i, corrC (ρ i) G₀ G₁ v = 0 := by sorry
