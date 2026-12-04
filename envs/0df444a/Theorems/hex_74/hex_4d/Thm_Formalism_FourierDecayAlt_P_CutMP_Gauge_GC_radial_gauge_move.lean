-- Prove2me | Theorems.hex_74.hex_4d.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_radial_gauge_move
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.radial_gauge_move
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:06:33.298995+00:00
-- url     : https://prove2.me/theorems/744df6ed-2ad0-5871-84a0-05c824ce0f06
-- title:
--   GC: radial gauge move
-- statement:
--   The GC construction uses the radial gauge move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRMove.lean#L11-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRMove.lean#L11-L198

import Definitions.hex_04.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCRefTraceCut
import Definitions.hex_b3.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCSecMove
import Definitions.hex_69.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.radial_gauge_move : GTRMove := by sorry
