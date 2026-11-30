-- Prove2me | Theorems.hex_4f.hex_a9.Thm_Formalism_InvariantFactorPaths_PW_Top_weylInt
-- name    : Formalism.InvariantFactorPaths.PW.Top.weylInt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T01:42:45.852863+00:00
-- url     : https://prove2.me/theorems/4fa9314d-f0a0-5343-8231-2a954a4debb9
-- title:
--   Top: weyl Int
-- statement:
--   The Top construction uses the weyl Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/TraceIsometryWeights/DischargeHeightBound.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/TraceIsometryWeights/DischargeHeightBound.lean#L8-L8

import Definitions.hex_06.hex_f2.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_FinalP
import Definitions.hex_99.hex_b4.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_WeylInt
import Definitions.hex_d3.hex_b4.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_ZpClosedToAddSubgroup
import Definitions.hex_de.hex_3f.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_CompEqZeroOfNotDle
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.PW Formalism.InvariantFactorPaths.PW.Top

theorem Formalism.InvariantFactorPaths.PW.Top.weylInt : WeylInt := by sorry
