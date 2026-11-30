-- Prove2me | Theorems.hex_78.hex_97.Thm_PositivityTheory_Xgp_per_int_dens_cont
-- name    : PositivityTheory.Xgp.per_int.dens_cont
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:58:14.032414+00:00
-- url     : https://prove2.me/theorems/7897bdd2-f49e-58f9-b95b-31848a576982
-- title:
--   per int: dens cont
-- statement:
--   The per int construction uses the dens cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XPerInt.lean#L30-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XPerInt.lean#L30-L64

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_74.hex_4d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerPoint
import Definitions.hex_37.hex_1d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPolyDelta
import Definitions.hex_f4.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralMultilinearExpansion
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_67.hex_22.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.per_int

theorem PositivityTheory.Xgp.per_int.dens_cont {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (U : Set X) (hU : IsOpen U)
    (th : Fin e → LocPot X) (ph : Fin e → X → ℝ) (hth : ∀ i, IsPotential A (th i))
    (hph : ∀ i, A.SmoothOn U (ph i)) (j : Fin A.n) (y₀ : Fin e → ℂ) (hy₀ : y₀ ∈ (A.chart j).target)
    (hyU : (A.chart j).symm y₀ ∈ U) :
    ContinuousAt (locDens A (fun i => th i + LocPot.ofFun (ph i)) j) y₀ := by sorry
