-- Prove2me | Theorems.hex_c4.hex_0c.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gTSS_of_adj
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTSS_of_adj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:17:59.708522+00:00
-- url     : https://prove2.me/theorems/c40c7164-0134-587f-b247-5b333b95b579
-- title:
--   GC: g TSS of adj
-- statement:
--   The GC construction uses the g TSS of adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/cut_GCore_GTSS.lean#L12-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/cut_GCore_GTSS.lean#L12-L12

import Definitions.hex_63.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSLocal
import Definitions.hex_7e.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSConst
import Definitions.hex_12.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSPhase
import Definitions.hex_79.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLRadT
import Definitions.hex_63.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdj
import Definitions.hex_3f.hex_21.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTSS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTSS_of_adj : GTSSAdjPt → GTSS := by sorry
