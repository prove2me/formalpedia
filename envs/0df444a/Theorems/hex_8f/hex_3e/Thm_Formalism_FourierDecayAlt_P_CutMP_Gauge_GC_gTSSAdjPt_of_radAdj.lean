-- Prove2me | Theorems.hex_8f.hex_3e.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gTSSAdjPt_of_radAdj
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTSSAdjPt_of_radAdj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:34:05.397823+00:00
-- url     : https://prove2.me/theorems/8f3edb8b-bc1d-51b2-97d0-e0b4ee1fec5a
-- title:
--   GC: g TSSAdj Pt of rad Adj
-- statement:
--   The GC construction uses the g TSSAdj Pt of rad Adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTSSAdj.lean#L96-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTSSAdj.lean#L96-L266

import Definitions.hex_8b.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdjH
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Definitions.hex_63.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSAdj Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSAdjH Formalism.FourierDecayAlt.P.NFx4

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTSSAdjPt_of_radAdj : GTRadAdj → GTSSAdjPt := by sorry
