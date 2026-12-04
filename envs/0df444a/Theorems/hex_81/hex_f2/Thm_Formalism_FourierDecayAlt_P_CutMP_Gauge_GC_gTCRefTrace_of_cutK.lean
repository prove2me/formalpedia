-- Prove2me | Theorems.hex_81.hex_f2.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gTCRefTrace_of_cutK
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTCRefTrace_of_cutK
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:17:27.820484+00:00
-- url     : https://prove2.me/theorems/81f23b10-af45-5a98-aad0-a0b2f43f43b8
-- title:
--   GC: g TCRef Trace of cut K
-- statement:
--   The GC construction uses the g TCRef Trace of cut K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRotCut.lean#L143-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRotCut.lean#L143-L199

import Definitions.hex_04.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCRefTraceCut
import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTCRefTrace_of_cutK : GTCRefTraceOfCutK := by sorry
