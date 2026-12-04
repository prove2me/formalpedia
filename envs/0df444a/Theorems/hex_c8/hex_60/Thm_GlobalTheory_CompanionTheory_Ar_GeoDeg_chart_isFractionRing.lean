-- Prove2me | Theorems.hex_c8.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_chart_isFractionRing
-- name    : GlobalTheory.CompanionTheory.Ar.GeoDeg.chart_isFractionRing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:59:11.336151+00:00
-- url     : https://prove2.me/theorems/c860be8b-4740-5779-b27c-19351cd8ed5e
-- title:
--   Geo Deg: chart is Fraction Ring
-- statement:
--   The Geo Deg construction uses the chart is Fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimeIsMaximalOfIsFractionRing.lean#L83-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimeIsMaximalOfIsFractionRing.lean#L83-L91

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_ac.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_OneNotMemOfIsPrime
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_43.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveVerticalPointChart
import Definitions.hex_a2.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveVertPointResidue
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_41.hex_0e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ExistsAlgPtOff
import Definitions.hex_72.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIsMaximalOfIsFractionRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GeoDeg
open MvPolynomial GroundTheory.FunctionField
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)]
  {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K] [IsFunctionField (ZMod p) K]
omit [Fact p.Prime] [Algebra (ZMod p) K] [IsFunctionField (ZMod p) K]

theorem GlobalTheory.CompanionTheory.Ar.GeoDeg.chart_isFractionRing (w : (Σ k, J k) → K) (hbir : Birational w) (c : ∀ k, J k)
    (hc : ∀ k, w ⟨k, c k⟩ ≠ 0) : IsFractionRing (chartRingZ w c) K := by sorry
