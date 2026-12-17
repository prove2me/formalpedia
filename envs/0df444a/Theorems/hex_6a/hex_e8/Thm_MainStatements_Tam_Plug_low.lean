-- Prove2me | Theorems.hex_6a.hex_e8.Thm_MainStatements_Tam_Plug_low
-- name    : MainStatements.Tam.Plug.low
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:46:44.861484+00:00
-- url     : https://prove2.me/theorems/6ae80cfc-6a7b-5751-b649-394f92a81a59
-- title:
--   Plug: low
-- statement:
--   The Plug construction uses the low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/ConstantSupremum/Imports.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/ConstantSupremum/Imports.lean#L15-L15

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
import Theorems.hex_68.hex_a6.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_low
import Theorems.hex_3c.hex_00.Thm_MainStatements_Tam_low

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MainStatements MainStatements.Tam MainStatements.Tam.Plug

theorem MainStatements.Tam.Plug.low : LowSt := by sorry
