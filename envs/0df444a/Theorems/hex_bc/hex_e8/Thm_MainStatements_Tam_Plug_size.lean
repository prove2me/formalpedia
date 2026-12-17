-- Prove2me | Theorems.hex_bc.hex_e8.Thm_MainStatements_Tam_Plug_size
-- name    : MainStatements.Tam.Plug.size
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:54:33.192365+00:00
-- url     : https://prove2.me/theorems/bce85825-bfa0-5f76-b131-ef033cecaeb4
-- title:
--   Plug: size
-- statement:
--   The Plug construction uses the size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/ConstantSupremum/Imports.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/ConstantSupremum/Imports.lean#L19-L19

import Definitions.hex_fc.hex_43.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_ProductMapEquality_PiCdEqMap
import Definitions.hex_40.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_LevelStabilisers_MemStabOfLev
import Definitions.hex_e9.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_UpperFactors_FactorUpper
import Definitions.hex_13.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_InverseMultiplication_IsKMInvMul
import Definitions.hex_9c.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_ExponentialThreeBound_LeExpThree
import Definitions.hex_b0.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_BoxExistence_ExistsBox
import Definitions.hex_7d.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_MeasureSumBounds_SumMuFLe
import Definitions.hex_d2.hex_f9.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_FormalDegreeRankTwo_FinrankEqTwoFdeg
import Definitions.hex_cb.hex_83.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_ConstantSupremum_Tube0
import Definitions.hex_a9.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_ConstantSupremum_Imports
import Theorems.hex_23.hex_1f.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_size
import Theorems.hex_e2.hex_e5.Thm_MainStatements_Tam_size

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MainStatements MainStatements.Tam MainStatements.Tam.Plug

theorem MainStatements.Tam.Plug.size : SizeSt := by sorry
