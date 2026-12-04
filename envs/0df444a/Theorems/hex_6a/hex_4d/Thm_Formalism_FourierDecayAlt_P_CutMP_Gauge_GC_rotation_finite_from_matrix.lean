-- Prove2me | Theorems.hex_6a.hex_4d.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_rotation_finite_from_matrix
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.rotation_finite_from_matrix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:04:47.81101+00:00
-- url     : https://prove2.me/theorems/6a4dbe19-60e0-561b-996c-a30ad11bf44d
-- title:
--   GC: rotation finite from matrix
-- statement:
--   The GC construction uses the rotation finite from matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRFinFrom.lean#L22-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRFinFrom.lean#L22-L106

import Definitions.hex_a7.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRMatFrom
import Definitions.hex_61.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeB
import Definitions.hex_65.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRFinFrom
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open RRMat RRFin

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.rotation_finite_from_matrix : GTRRFinFrom := by sorry
