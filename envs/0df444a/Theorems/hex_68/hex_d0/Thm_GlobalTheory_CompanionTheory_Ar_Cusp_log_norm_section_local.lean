-- Prove2me | Theorems.hex_68.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_log_norm_section_local
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.log_norm_section_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:26:12.647866+00:00
-- url     : https://prove2.me/theorems/68d00efe-2dbb-5aff-a209-8d27a6aca921
-- title:
--   Cusp: log norm section local
-- statement:
--   The Cusp construction uses the log norm section local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedHodgeHeightLimit.lean#L44-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedHodgeHeightLimit.lean#L44-L70

import Mathlib
import Definitions.hex_45.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PositionPot
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_c6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralModelFormulaStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Definitions.hex_46.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedHodgeHeightLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M
variable {e : ℕ} {X : Type} [TopologicalSpace X] {I : Type} [Fintype I]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.log_norm_section_local (A : FinHolAtlas e X) {U : Set X} (hU : IsOpen U) {s : X → I → ℂ}
    (hs : ∀ p, A.HoloOn U fun y => s y p) {y₀ : X} (hy₀ : y₀ ∈ U) {T : (I → ℂ) → ℂ}
    (hT : AnalyticAt ℂ T (s y₀)) (hT0 : T (s y₀) ≠ 0) {Q : (I → ℂ) → Prop}
    (hQ : ∀ᶠ z in 𝓝 (s y₀), Q z) :
    ∃ U' : Set X, IsOpen U' ∧ y₀ ∈ U' ∧ U' ⊆ U ∧ (∀ y ∈ U', Q (s y)) ∧ ∃ G : X → ℂ, A.HoloOn U' G ∧
      ∀ y ∈ U', Real.log ‖T (s y)‖ = (G y).re := by sorry
