-- Prove2me | Theorems.hex_a3.hex_96.Thm_SquareStatements_good_tower_antisymmetry_of
-- name    : SquareStatements.good_tower_antisymmetry_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:19:35.06064+00:00
-- url     : https://prove2.me/theorems/a39628d2-6edb-5fae-aca7-e3292e780714
-- title:
--   Square Statements: good tower antisymmetry of
-- statement:
--   The Square Statements construction uses the good tower antisymmetry of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/GoodTowerAntisymmetryOf.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/GoodTowerAntisymmetryOf.lean#L20-L25

import Definitions.hex_1a.hex_5e.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_ChooseTwoAdd
import Definitions.hex_4c.hex_b6.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SqOf
import Definitions.hex_19.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AntisymmetryStatement
import Definitions.hex_8e.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AgreementPositiveStatement
import Definitions.hex_bc.hex_da.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_GoodTowerAntisymmetryOf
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
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top

theorem SquareStatements.good_tower_antisymmetry_of (hX : StX) (hAlg : StAlg) (hHt : StHt) (hSing : StSing) (hBase : StBase) (hCmp : StCmp)
    (hI8 : AntisymmetryFibreSquares) : GoodTowerAntisymmetry := by sorry
