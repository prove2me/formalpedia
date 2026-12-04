-- Prove2me | Theorems.hex_77.hex_d6.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRFin_hasDerivAt_rotExp
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRFin.hasDerivAt_rotExp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:11:25.191149+00:00
-- url     : https://prove2.me/theorems/77d677ba-77c0-520c-ae36-34fa289763a8
-- title:
--   RRFin: has Deriv At rot Exp
-- statement:
--   The RRFin construction uses the has Deriv At rot Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRFinFrom.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRFinFrom.lean#L14-L17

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
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRFin

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRFin.hasDerivAt_rotExp (m : ℂ) :
    HasDerivAt (fun φ : ℝ => Complex.exp (m * (φ : ℂ) * Complex.I)) (m * Complex.I) 0 := by sorry
