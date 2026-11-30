-- Prove2me | Theorems.hex_8f.hex_31.Thm_GlobalTheory_MatHaarDensity_density_of_chart
-- name    : GlobalTheory.MatHaarDensity.density_of_chart
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:42:02.171785+00:00
-- url     : https://prove2.me/theorems/8f31ac0d-0b5f-5395-b942-fb7352ef9d64
-- title:
--   Mat Haar Density: density of chart
-- statement:
--   The Mat Haar Density construction uses the density of chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUniqueHaarDensityAtIdentity.lean#L19-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUniqueHaarDensityAtIdentity.lean#L19-L74

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDensityOriginOfAlmostHomogeneous
import Definitions.hex_b4.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqExpLocalChart
import Definitions.hex_fb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheoremStatement
import Definitions.hex_ef.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.MatHaarDensity
open GlobalTheory.ExpBallSandwich

theorem GlobalTheory.MatHaarDensity.density_of_chart (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (M : Type) [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (l : Measure V) [l.IsAddHaarMeasure] (μ : Measure M)
    (δ : ℝ) (φ : V → M) (hδ : 0 < δ) (hc : Continuous φ) (hi : Set.InjOn φ (Metric.ball 0 δ))
    (hfin : μ (φ '' Metric.ball 0 δ) < ⊤) (hpos : ∀ r : ℝ, 0 < r → μ (φ '' Metric.ball 0 r) ≠ 0)
    (hs : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ η : ℝ, 0 < η ∧ ∀ x : V, ‖x‖ < η →
      ∃ τ : M → M, Measurable τ ∧ μ.map τ = μ ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      φ '' Metric.ball x ((1 - ε) * r) ⊆ τ ⁻¹' (φ '' Metric.ball 0 r) ∧
      τ ⁻¹' (φ '' Metric.ball 0 r) ⊆ φ '' Metric.ball x ((1 + ε) * r)) :
    ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧
      Tendsto (fun r : ℝ => μ (φ '' Metric.ball 0 r) / l (Metric.ball 0 r)) (𝓝[>] 0) (𝓝 c) := by sorry
