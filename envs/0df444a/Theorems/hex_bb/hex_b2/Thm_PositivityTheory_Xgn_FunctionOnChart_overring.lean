-- Prove2me | Theorems.hex_bb.hex_b2.Thm_PositivityTheory_Xgn_FunctionOnChart_overring
-- name    : PositivityTheory.Xgn.FunctionOnChart.overring
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:48:46.233485+00:00
-- url     : https://prove2.me/theorems/bbb2d1ff-23d1-58e4-ac15-e37f2bb9c2bf
-- title:
--   Function On Chart: overring
-- statement:
--   The Function On Chart construction uses the overring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsFunctionOnChart.lean#L37-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsFunctionOnChart.lean#L37-L71

import Mathlib
import Definitions.hex_8e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeIntegralModelsStatement
import Definitions.hex_7c.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyCoordIdealStatement
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_15.hex_f4.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsFunctionOnChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.FunctionOnChart

theorem PositivityTheory.Xgn.FunctionOnChart.overring {R₀ R Ω : Type} [CommRing R₀] [IsDomain R₀] [CommRing R] [IsDomain R] [Field Ω]
    [Algebra R₀ Ω] [Algebra R Ω] [IsIntegrallyClosed R₀] [IsFractionRing R₀ Ω]
    (hinj : Function.Injective (algebraMap R Ω))
    (hle : ∀ x : R₀, ∃ r : R, algebraMap R Ω r = algebraMap R₀ Ω x)
    (hden : ∀ r : R, ∃ (s x : R₀) (u : R), algebraMap R₀ Ω s * algebraMap R Ω u = 1 ∧
      algebraMap R Ω r * algebraMap R₀ Ω s = algebraMap R₀ Ω x) :
    IsIntegrallyClosed R ∧ IsFractionRing R Ω := by sorry
