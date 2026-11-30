-- Prove2me | Theorems.hex_cf.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_continuousOn_of_holoOn
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.continuousOn_of_holoOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:25:47.08947+00:00
-- url     : https://prove2.me/theorems/cfb86116-7f9d-5c3d-92e3-b9fbe3cde974
-- title:
--   Cusp: continuous On of holo On
-- statement:
--   The Cusp construction uses the continuous On of holo On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedHodgeHeightLimit.lean#L26-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedHodgeHeightLimit.lean#L26-L42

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

theorem GlobalTheory.CompanionTheory.Ar.Cusp.continuousOn_of_holoOn (A : FinHolAtlas e X) {U : Set X} {s : X → I → ℂ}
    (hU : IsOpen U) (hs : ∀ p, A.HoloOn U fun y => s y p) : ContinuousOn s U := by sorry
