-- Prove2me | Theorems.hex_72.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_chart_shift
-- name    : GlobalTheory.CompanionTheory.Ar.Num.PreFamExt.chart_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:09:27.607159+00:00
-- url     : https://prove2.me/theorems/72a26d30-cc50-55d3-b631-3600af54c0b5
-- title:
--   Pre Fam Ext: chart shift
-- statement:
--   The Pre Fam Ext construction uses the chart shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelDescentGenericFibre.lean#L143-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelDescentGenericFibre.lean#L143-L168

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_42.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBaseChangeLargerRingHoldsStatement
import Definitions.hex_98.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerLiftOfEmbedding
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_90.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentGenericFibre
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
variable {O O' Ω Ω' : Type} [CommRing O] [CommRing O'] [Field Ω] [Field Ω'] [Algebra O O'] [Algebra O Ω]
  [Algebra Ω Ω'] [Algebra O' Ω'] [Algebra O Ω'] [IsScalarTower O O' Ω'] [IsScalarTower O Ω Ω']
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]

theorem GlobalTheory.CompanionTheory.Ar.Num.PreFamExt.chart_shift {ι : Type} (x : ι → Ω') {s t : ι} (hs : x s ≠ 0) (ht : x t ≠ 0) {a : Ω'}
    (ha : a ∈ chartRing O' x s) : ∃ m : ℕ, (x s / x t) ^ m * a ∈ chartRing O' x t := by sorry
