-- Prove2me | Theorems.hex_c9.hex_64.Thm_SquareStatements_antisymmetry_of_singular_statement
-- name    : SquareStatements.antisymmetry_of_singular_statement
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:27:50.13961+00:00
-- url     : https://prove2.me/theorems/c964c055-be1b-506f-89cd-43f41ff79936
-- title:
--   Square Statements: antisymmetry of singular statement
-- statement:
--   The Square Statements construction uses the antisymmetry of singular statement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/AntisymmetryOfSingularStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/AntisymmetryOfSingularStatement.lean#L13-L14

import Definitions.hex_bc.hex_da.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_GoodTowerAntisymmetryOf
import Definitions.hex_5e.hex_91.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SmoothComb
import Definitions.hex_7c.hex_f2.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_IsMultiHomogRenameBaseInc
import Definitions.hex_1f.hex_69.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_EmbImmersion
import Definitions.hex_e1.hex_b0.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_StFormB
import Definitions.hex_43.hex_bd.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_HtCancel
import Definitions.hex_39.hex_f0.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_ExistsBase
import Definitions.hex_a3.hex_89.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_PolySmulOfSameSing
import Definitions.hex_5f.hex_9d.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_AntisymmetryTranspositionFactor
import Definitions.hex_ba.hex_38.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_AntisymmetryOfSingularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SquareStatements

theorem SquareStatements.antisymmetry_of_singular_statement (hSing : StSing) : GoodTowerAntisymmetry := by sorry
