-- Prove2me | Theorems.hex_5b.hex_2f.Thm_SquareStatements_choose_two_add
-- name    : SquareStatements.choose_two_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:18:43.738222+00:00
-- url     : https://prove2.me/theorems/5b2fd4a8-2b46-53ed-a21f-045a8f5e1748
-- title:
--   Square Statements: choose two add
-- statement:
--   The Square Statements construction uses the choose two add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/ChooseTwoAdd.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/ChooseTwoAdd.lean#L21-L27

import Definitions.hex_5f.hex_4c.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_AntisymmetryFibreSquares
import Definitions.hex_e6.hex_31.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelExistsOfGivenStatement
import Definitions.hex_0e.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseMetricExistsOfGivenStatement
import Definitions.hex_b0.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelArithDimensionBoundaryStatement
import Definitions.hex_93.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticDataUniformisedStatement
import Definitions.hex_ec.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverDegreeOneRealisationStatement
import Definitions.hex_49.hex_17.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverRealisationPullbackStatement
import Definitions.hex_92.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFlagXdegStatement
import Definitions.hex_72.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBirationalArithVarStatement
import Definitions.hex_30.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CmHostRankBounds
import Definitions.hex_2e.hex_76.Def_Development_WeilBound_CoreStatements_FlagImmersions_SumFundOnRoot
import Definitions.hex_1a.hex_5e.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_ChooseTwoAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SquareStatements
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights (antisymDegree)

theorem SquareStatements.choose_two_add (j m : ℕ) : (j + m).choose 2 = j * m + j.choose 2 + m.choose 2 := by sorry
