-- Prove2me | Theorems.hex_9e.hex_48.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gTCLocal_of_cut
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTCLocal_of_cut
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T06:24:24.221793+00:00
-- url     : https://prove2.me/theorems/9e481483-9217-571e-94d9-8d996825cb37
-- title:
--   GC: g TCLocal of cut
-- statement:
--   The GC construction uses the g TCLocal of cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCLocalCut.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCLocalCut.lean#L51-L55

import Definitions.hex_79.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTConnCut
import Definitions.hex_ba.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLocalCut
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

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTCLocal_of_cut : GTCLocalOfCut := by sorry
