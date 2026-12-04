-- Prove2me | Theorems.hex_d9.hex_e1.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSReal_gauge_reality_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSReal.gauge_reality_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:43:33.339151+00:00
-- url     : https://prove2.me/theorems/d9e120fe-2b16-59f8-9e46-c2e3efcbb78a
-- title:
--   SSReal: gauge reality holds
-- statement:
--   The SSReal construction uses the gauge reality holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTConnReal.lean#L265-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTConnReal.lean#L265-L448

import Definitions.hex_8b.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdjH
import Definitions.hex_7e.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSConst
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Definitions.hex_cf.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSReal
open Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
set_option maxHeartbeats 4000000

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSReal.gauge_reality_holds : GTCReal := by sorry
