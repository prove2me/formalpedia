-- Prove2me | Theorems.hex_cd.hex_9e.Thm_PositivityTheory_Xgn_TestGroupPoint_Par_isUnit_natCast
-- name    : PositivityTheory.Xgn.TestGroupPoint.Par.isUnit_natCast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:06:36.741844+00:00
-- url     : https://prove2.me/theorems/cd9e346f-b044-5f0a-a495-636a7b58c9d5
-- title:
--   Par: is Unit nat Cast
-- statement:
--   The Par construction uses the is Unit nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/IsIntegrallyClosedOfDenomBis.lean#L63-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/IsIntegrallyClosedOfDenomBis.lean#L63-L77

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_d2.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PointHTOfFarguesHodgeTateStatement
import Definitions.hex_ec.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionPointsDefinedGenericStatement
import Definitions.hex_8e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeIntegralModelsStatement
import Definitions.hex_50.hex_18.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatPar
import Definitions.hex_8e.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLat
import Definitions.hex_79.hex_26.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatPol
import Definitions.hex_7c.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyCoordIdealStatement
import Definitions.hex_5a.hex_db.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsIntegrallyClosedOfDenomBis
import Theorems.hex_7d.hex_dd.Thm_GlobalTheory_StabTriv_isUnit_natCast
import Theorems.hex_04.hex_0c.Thm_GlobalTheory_ThetaInValues_isUnit_natCast
import Theorems.hex_80.hex_51.Thm_GlobalTheory_UnivPol_isUnit_natCast
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint PositivityTheory.Xgn.TestGroupPoint.Par

theorem PositivityTheory.Xgn.TestGroupPoint.Par.isUnit_natCast {A O : Type} [CommRing A] [CommRing O] [Algebra A O]
    (m : Ideal A) [m.IsPrime] [IsLocalization.AtPrime O m] (p : ℕ) [Fact p.Prime] (hpm : (p : A) ∈ m) (b : ℕ)
    (hb : ¬ p ∣ b) : IsUnit (b : O) := by sorry
