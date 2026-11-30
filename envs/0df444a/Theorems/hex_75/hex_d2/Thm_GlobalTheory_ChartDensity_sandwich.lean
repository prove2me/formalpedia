-- Prove2me | Theorems.hex_75.hex_d2.Thm_GlobalTheory_ChartDensity_sandwich
-- name    : GlobalTheory.ChartDensity.sandwich
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:35:35.075559+00:00
-- url     : https://prove2.me/theorems/75d235e3-5f7f-591a-842e-ad52ea01f4ac
-- title:
--   Chart Density: sandwich
-- statement:
--   The Chart Density construction uses the sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DensityInChart.lean#L241-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DensityInChart.lean#L241-L305

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_50.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheorem
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDensityOriginOfAlmostHomogeneous
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChart
import Theorems.hex_44.hex_f2.Thm_Formalism_FourierDecayAlt_P_B2x3_sandwich
import Theorems.hex_10.hex_1c.Thm_GlobalTheory_MatHaarDensity_sandwich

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
open GlobalTheory GlobalTheory.ChartDensity
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.ChartDensity.sandwich (S : Set A) (J : V →L[ℝ] A) (P : A →L[ℝ] V) (hP : ∀ x, P (J x) = x)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hexp : ∀ x, NormedSpace.exp (J x) ∈ S)
    (Λ : A → V) (hΛ : HasStrictFDerivAt Λ P 1) (hl : ∀ᶠ x in 𝓝 (0 : V), Λ (NormedSpace.exp (J x)) = x)
    (hr : ∀ᶠ g in 𝓝 (1 : A), g ∈ S → NormedSpace.exp (J (Λ g)) = g) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : V, ‖x‖ < δ → ∀ᶠ r in 𝓝[>] (0:ℝ),
      (∀ z ∈ Metric.ball x ((1 - ε) * r), ∃ y ∈ Metric.ball (0 : V) r,
        NormedSpace.exp (J y) = NormedSpace.exp (J (-x)) * NormedSpace.exp (J z)) ∧
      (∀ y ∈ Metric.ball (0 : V) r, ∃ z ∈ Metric.ball x ((1 + ε) * r),
        NormedSpace.exp (J z) = NormedSpace.exp (J x) * NormedSpace.exp (J y)) := by sorry
