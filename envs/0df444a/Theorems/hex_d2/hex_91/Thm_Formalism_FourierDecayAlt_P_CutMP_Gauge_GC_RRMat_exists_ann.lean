-- Prove2me | Theorems.hex_d2.hex_91.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_exists_ann
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat.exists_ann
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:19:11.920464+00:00
-- url     : https://prove2.me/theorems/d2912a5a-868f-5cd7-9faa-6024e30ba783
-- title:
--   RRMat: exists ann
-- statement:
--   The RRMat construction uses the exists ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRMatFrom.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRMatFrom.lean#L24-L27

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_b1.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolPhaseRel
import Definitions.hex_a7.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRMatFrom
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
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat.exists_ann (P : M.Par) : ∃ ζ : ℂ, P.TT < Complex.normSq ζ := by sorry
