-- Prove2me | Theorems.hex_82.hex_92.Thm_MultiProjectiveCoordinates_Val_exists_hom
-- name    : MultiProjectiveCoordinates.Val.exists_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:34.196295+00:00
-- url     : https://prove2.me/theorems/8292fa46-61c9-5fbd-86af-cc37a969368c
-- title:
--   Val: exists hom
-- statement:
--   The Val construction uses the exists hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/MhbNeg.lean#L105-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/MhbNeg.lean#L105-L130

import Mathlib
import Definitions.hex_4e.hex_2c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SectionInputs
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_30.hex_54.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_MhbNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MultiProjectiveCoordinates MultiProjectiveCoordinates.Val
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar.Small
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {𝕜 : Type} [Field 𝕜]
variable {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → 𝕜}

theorem MultiProjectiveCoordinates.Val.exists_hom [CharZero 𝕜] {F : Type} [Field F] [NumberField F] [Algebra F Ω]
    (hz : ∀ f ∈ mCoordIdeal y, aeval z f = 0) {ω : F} (hω : Algebra.adjoin ℚ {ω} = ⊤) {x : 𝕜}
    (hx : V y z (algebraMap F Ω ω) x) : ∃ φ : F →+* 𝕜, ∀ θ : F, V y z (algebraMap F Ω θ) (φ θ) := by sorry
