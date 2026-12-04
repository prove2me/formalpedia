-- Prove2me | Theorems.hex_8e.hex_8d.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gTCCurv_of_ref
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTCCurv_of_ref
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:33:56.877675+00:00
-- url     : https://prove2.me/theorems/8e8d4487-9587-5978-9887-61b74358306c
-- title:
--   GC: g TCCurv of ref
-- statement:
--   The GC construction uses the g TCCurv of ref property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCHolRest.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCHolRest.lean#L28-L29

import Definitions.hex_85.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolCut
import Definitions.hex_c2.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolPh
import Definitions.hex_b1.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolPhaseRel
import Definitions.hex_f3.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolConnUniq
import Definitions.hex_02.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeC
import Definitions.hex_05.hex_3c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolRest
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

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTCCurv_of_ref (hRef : GTCRef) : GTCCurv := by sorry
