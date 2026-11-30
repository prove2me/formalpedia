-- Prove2me | Theorems.hex_b1.hex_47.Thm_PositivityTheory_Xgn_LatticeHeightUnit_epiSp
-- name    : PositivityTheory.Xgn.LatticeHeightUnit.epiSp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:57:49.718953+00:00
-- url     : https://prove2.me/theorems/b147675e-67f6-50f7-b42a-a6672ad4d3cc
-- title:
--   Lattice Height Unit: epi Sp
-- statement:
--   The Lattice Height Unit construction uses the epi Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/NatAbsDiscrMemDifferent.lean#L79-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/NatAbsDiscrMemDifferent.lean#L79-L100

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_54.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsGenOfIsVBOne
import Definitions.hex_17.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HtWSpanSingleton
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_1b.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateEigenLatticeEq
import Definitions.hex_81.hex_4a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_NatAbsDiscrMemDifferent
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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LatticeHeightUnit

theorem PositivityTheory.Xgn.LatticeHeightUnit.epiSp {Ω K : Type} [Field Ω] [Field K] (a : Ω →+* K) : Epi (spMap a) := by sorry
