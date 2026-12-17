-- Prove2me | Theorems.hex_c2.hex_93.Thm_PositivityTheory_Xgn_SequenceTestFunction_exists_denom
-- name    : PositivityTheory.Xgn.SequenceTestFunction.exists_denom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:09:42.657482+00:00
-- url     : https://prove2.me/theorems/c2935ec1-23e8-5ec3-874c-60be8cdfd815
-- title:
--   Sequence Test Function: exists denom
-- statement:
--   The Sequence Test Function construction uses the exists denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/SequenceTestFunction.lean#L80-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/SequenceTestFunction.lean#L80-L107

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_df.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateChartIntegralStatement
import Definitions.hex_a8.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PointHTOfFargues
import Definitions.hex_ec.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionPointsDefinedGenericStatement
import Definitions.hex_8e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeIntegralModelsStatement
import Definitions.hex_50.hex_18.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatPar
import Definitions.hex_8e.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLat
import Definitions.hex_79.hex_26.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatPol
import Definitions.hex_7c.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyCoordIdealStatement
import Definitions.hex_fe.hex_55.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceTestFunction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e2.hex_3d.Thm_Formalism_HN_PlaceLattice_exists_denom
import Theorems.hex_0d.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_BT_QFGroup_exists_denom
import Theorems.hex_d6.hex_f1.Thm_GlobalTheory_GenericLB_exists_denom
import Theorems.hex_5c.hex_6d.Thm_GlobalTheory_IntegralCombination_exists_denom
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SequenceTestFunction

theorem PositivityTheory.Xgn.SequenceTestFunction.exists_denom {o A O Ω : Type} [CommRing o] [CommRing A] [CommRing O] [Field Ω] [Algebra o Ω] [Algebra A Ω]
    [Algebra A O] [Algebra O Ω] [IsScalarTower A O Ω] (M : Submonoid A) [IsLocalization M O] (T : Set Ω)
    (hA : ∀ a : A, algebraMap A Ω a ∈ Algebra.adjoin o T) {w : Ω} (hw : w ∈ Algebra.adjoin O T) :
    ∃ s : M, w * algebraMap A Ω s ∈ Algebra.adjoin o T := by sorry
