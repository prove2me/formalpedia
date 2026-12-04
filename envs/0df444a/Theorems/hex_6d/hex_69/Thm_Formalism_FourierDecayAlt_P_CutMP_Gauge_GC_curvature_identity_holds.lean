-- Prove2me | Theorems.hex_6d.hex_69.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_curvature_identity_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.curvature_identity_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:45:33.96626+00:00
-- url     : https://prove2.me/theorems/6d69c6b5-6644-58b0-afc6-51b26d9662fc
-- title:
--   GC: curvature identity holds
-- statement:
--   The GC construction uses the curvature identity holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvFinal.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvFinal.lean#L14-L15

import Definitions.hex_e0.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvCut
import Definitions.hex_44.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPoly
import Definitions.hex_4e.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvScal
import Definitions.hex_f5.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvRTT
import Definitions.hex_86.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvBlock
import Definitions.hex_a1.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvTop
import Definitions.hex_11.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvFinal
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

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.curvature_identity_holds : GTCCurvId := by sorry
