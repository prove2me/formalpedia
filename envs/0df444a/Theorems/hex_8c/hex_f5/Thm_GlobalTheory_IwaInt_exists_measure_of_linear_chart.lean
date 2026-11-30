-- Prove2me | Theorems.hex_8c.hex_f5.Thm_GlobalTheory_IwaInt_exists_measure_of_linear_chart
-- name    : GlobalTheory.IwaInt.exists_measure_of_linear_chart
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:10:26.17172+00:00
-- url     : https://prove2.me/theorems/8cf5a7d0-7d76-5ca5-9f41-7b23465e2b45
-- title:
--   Iwa Int: exists measure of linear chart
-- statement:
--   The Iwa Int construction uses the exists measure of linear chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralEquivariantLeftInvariant.lean#L138-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralEquivariantLeftInvariant.lean#L138-L225

import Mathlib
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstSecondCountableSub
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralEquivariantLeftInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.Dec GlobalTheory.IwaInt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.IwaInt
open Formalism.REAL

theorem GlobalTheory.IwaInt.exists_measure_of_linear_chart : ∀ (Γ ι : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MeasurableSpace Γ] [BorelSpace Γ] [Fintype ι]
    (c : Γ → (ι → ℝ)) (L R : Γ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))), Topology.IsOpenEmbedding c →
    (∀ x y, c (x * y) = L x (c y)) → (∀ x y, c (x * y) = R y (c x)) →
    L 1 = LinearMap.id → R 1 = LinearMap.id →
    (∀ x y, L (x * y) = L x ∘ₗ L y) → (∀ x y, R (x * y) = R y ∘ₗ R x) →
    Continuous (fun x => LinearMap.det (L x)) →
    ∃ μ : Measure Γ, SigmaFinite μ ∧ μ ≠ 0 ∧ μ.IsMulLeftInvariant ∧
      ∀ b, μ = ENNReal.ofReal |LinearMap.det (R b) / LinearMap.det (L b)| • Measure.map (fun x => x * b) μ := by sorry
