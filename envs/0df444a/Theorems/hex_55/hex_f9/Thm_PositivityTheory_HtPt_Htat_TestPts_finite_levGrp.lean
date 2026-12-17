-- Prove2me | Theorems.hex_55.hex_f9.Thm_PositivityTheory_HtPt_Htat_TestPts_finite_levGrp
-- name    : PositivityTheory.HtPt.Htat.TestPts.finite_levGrp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:01:45.486679+00:00
-- url     : https://prove2.me/theorems/55f961cc-c271-557f-8b43-b5955605adc5
-- title:
--   Test Pts: finite lev Grp
-- statement:
--   The Test Pts construction uses the finite lev Grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatTest.lean#L50-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatTest.lean#L50-L60

import Mathlib
import Definitions.hex_0d.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfFin
import Definitions.hex_f1.hex_c5.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatRed
import Definitions.hex_b0.hex_0f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcField
import Definitions.hex_25.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcTors
import Definitions.hex_12.hex_9c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieIso
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_1d.hex_60.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_ff.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateConstantDividesPSqStatement
import Definitions.hex_78.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TateIsoTorsionTowerStatement
import Definitions.hex_09.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionTowerWeilPairingStatement
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_bd.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelRankEqGeneric
import Definitions.hex_b2.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatTest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.TestPts

theorem PositivityTheory.HtPt.Htat.TestPts.finite_levGrp (La : Type) [AddCommGroup La] [Module.Finite ℤ La] (p n : ℕ) (hp : 0 < p) :
    Finite (LevGrp La p n) := by sorry
