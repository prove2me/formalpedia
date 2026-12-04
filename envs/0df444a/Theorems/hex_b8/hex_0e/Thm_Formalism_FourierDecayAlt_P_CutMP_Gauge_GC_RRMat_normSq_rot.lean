-- Prove2me | Theorems.hex_b8.hex_0e.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_normSq_rot
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat.normSq_rot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:50:53.795855+00:00
-- url     : https://prove2.me/theorems/b80e8afe-1d69-5d63-8c5c-6fe9969db5fc
-- title:
--   RRMat: norm Sq rot
-- statement:
--   The RRMat construction uses the norm Sq rot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRMatFrom.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRMatFrom.lean#L14-L17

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

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat.normSq_rot (ζ : ℂ) (φ : ℝ) :
    Complex.normSq (ζ * Complex.exp ((φ : ℂ) * Complex.I)) = Complex.normSq ζ := by sorry
