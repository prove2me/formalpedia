-- Prove2me | Theorems.hex_d1.hex_ab.Thm_GlobalTheory_T_sum_transgression_densities_partition_unity_eq_zero
-- name    : GlobalTheory.T.sum_transgression_densities_partition_unity_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:55:00.673946+00:00
-- url     : https://prove2.me/theorems/d1abc560-db04-56a5-8bb2-d23a50814173
-- title:
--   T: sum transgression densities partition unity eq zero
-- statement:
--   The T construction uses the sum transgression densities partition unity eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumTransgressionDensitiesPartitionUnityEqZeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumTransgressionDensitiesPartitionUnityEqZeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_21.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTransgressionDensitiesPartitionUnityEqZero
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_00.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTransgressionDensitiesPartitionUnityEqZeroStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_transgression_densities_partition_unity_eq_zero : ∀ {F : Type} [Field F] {σ : F →+* ℂ} {X : Var F} {m : ℕ} (E : Fr (ratOf X) (fun _ : Unit => m) 0) (O : X.X.Opens) (H H₀ : Mat (fun _ : Unit => m) X.Fn → CxPts X.str σ → Mat (fun _ : Unit => m) ℂ), ∀ {ι : Type} [Fintype ι] (ρ : ι → CxPts X.str σ → ℝ), (∀ i y, CInfAt (ρ i) y) → (∀ y, ∑ i, ρ i y = 1) → ∀ (c : AlgChart X.str σ X.dim) (y : CxPts X.str σ), y ∈ c.e.source → ∑ i, corrDens E H₀ H (ρ i) c y = 0 := by sorry
