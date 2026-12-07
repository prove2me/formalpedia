-- Prove2me | Theorems.hex_64.hex_0d.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gauge_construction_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gauge_construction_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:23:28.021255+00:00
-- url     : https://prove2.me/theorems/640d06ce-66b0-546f-8c7b-f8a42ce02283
-- title:
--   GC: gauge construction holds
-- statement:
--   The GC construction uses the gauge construction holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GaugeConstructionHolds.lean#L6-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GaugeConstructionHolds.lean#L6-L6

import Definitions.hex_eb.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreDone
import Definitions.hex_a6.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotK
import Definitions.hex_e7.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaugeConstructionHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gauge_construction_holds : GCore := by sorry
