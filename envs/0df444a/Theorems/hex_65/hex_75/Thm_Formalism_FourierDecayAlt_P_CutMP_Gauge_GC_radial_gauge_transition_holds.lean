-- Prove2me | Theorems.hex_65.hex_75.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_radial_gauge_transition_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.radial_gauge_transition_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:45:53.788562+00:00
-- url     : https://prove2.me/theorems/65750c87-beb4-5d59-94b4-ae6aa97cb4b1
-- title:
--   GC: radial gauge transition holds
-- statement:
--   The GC construction uses the radial gauge transition holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRTrans.lean#L93-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRTrans.lean#L93-L150

import Definitions.hex_04.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCRefTraceCut
import Definitions.hex_7e.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSConst
import Definitions.hex_e8.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRTrans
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
open Formalism.FourierDecayAlt.P.CutMP.Gauge

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.radial_gauge_transition_holds : GTRTrans := by sorry
