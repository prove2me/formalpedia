-- Prove2me | Theorems.hex_71.hex_04.Thm_GlobalTheory_ArithmeticHeightTower_Read1_isArithVar_qp
-- name    : GlobalTheory.ArithmeticHeightTower.Read1.isArithVar_qp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:11:38.724649+00:00
-- url     : https://prove2.me/theorems/7104e5fb-81b6-5871-b427-2f0905242fdf
-- title:
--   Read1: is Arith Var qp
-- statement:
--   The Read1 construction uses the is Arith Var qp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/ArakelovCycleHeights/ExistsMetricExtB.lean#L24-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/ArakelovCycleHeights/ExistsMetricExtB.lean#L24-L45

import Mathlib
import Definitions.hex_3d.hex_55.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_QpSndStr
import Definitions.hex_fc.hex_b8.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_Bridge
import Definitions.hex_4a.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArFormExistsOfInt
import Definitions.hex_9c.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArMixOfBaseInt
import Definitions.hex_47.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HeightProjectionOfInt
import Definitions.hex_36.hex_93.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_ExistsMetricExtB
import Theorems.hex_d5.hex_4a.Thm_GlobalTheory_FormalLog_CZ_cons

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Set MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.TwistTop
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory GlobalTheory.ArithmeticHeightTower GlobalTheory.ArithmeticHeightTower.Read1
open GlobalTheory.Amb GlobalTheory.AmbMetric GlobalTheory.Published GlobalTheory.Published.Amb

theorem GlobalTheory.ArithmeticHeightTower.Read1.isArithVar_qp (n' m : ℕ) (n : Fin (m + 1) → ℕ) :
    IsArithVar (qpStr n' m n) (∑ a, (Fin.cons n' n : Fin (m + 2) → ℕ) a) := by sorry
