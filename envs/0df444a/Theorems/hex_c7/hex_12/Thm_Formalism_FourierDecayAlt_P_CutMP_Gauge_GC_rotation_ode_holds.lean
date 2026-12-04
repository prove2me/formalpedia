-- Prove2me | Theorems.hex_c7.hex_12.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_rotation_ode_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.rotation_ode_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:17:47.561407+00:00
-- url     : https://prove2.me/theorems/c7124590-c41b-5012-a260-c006f4424fbf
-- title:
--   GC: rotation ode holds
-- statement:
--   The GC construction uses the rotation ode holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRODE.lean#L7-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRODE.lean#L7-L63

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_3a.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRODE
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

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.rotation_ode_holds : GTRRODE := by sorry
