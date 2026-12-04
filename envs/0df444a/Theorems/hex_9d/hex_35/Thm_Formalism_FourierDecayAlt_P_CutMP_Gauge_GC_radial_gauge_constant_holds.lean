-- Prove2me | Theorems.hex_9d.hex_35.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_radial_gauge_constant_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.radial_gauge_constant_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:05:54.592221+00:00
-- url     : https://prove2.me/theorems/9d35277b-dbaf-522e-9844-3136ee886c4c
-- title:
--   GC: radial gauge constant holds
-- statement:
--   The GC construction uses the radial gauge constant holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRConst.lean#L142-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRConst.lean#L142-L142

import Definitions.hex_04.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCRefTraceCut
import Definitions.hex_98.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferKAsm
import Definitions.hex_a2.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLine
import Definitions.hex_e3.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRConst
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

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.radial_gauge_constant_holds : GTRConst := by sorry
