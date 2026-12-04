-- Prove2me | Theorems.hex_6e.hex_66.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gTSSLocal_of_radT
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTSSLocal_of_radT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:47:13.745233+00:00
-- url     : https://prove2.me/theorems/6e660807-c81a-5614-bf26-eb106ff24987
-- title:
--   GC: g TSSLocal of rad T
-- statement:
--   The GC construction uses the g TSSLocal of rad T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTSSLocal.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTSSLocal.lean#L7-L13

import Definitions.hex_e6.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSLSliceDZ
import Definitions.hex_da.hex_ab.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSLSliceSS
import Definitions.hex_19.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSLMat
import Definitions.hex_63.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTSSLocal_of_radT : GTCLRadT → GTSSLocal := by sorry
