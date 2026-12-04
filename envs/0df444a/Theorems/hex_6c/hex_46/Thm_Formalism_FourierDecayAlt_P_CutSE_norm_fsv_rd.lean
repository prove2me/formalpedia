-- Prove2me | Theorems.hex_6c.hex_46.Thm_Formalism_FourierDecayAlt_P_CutSE_norm_fsv_rd
-- name    : Formalism.FourierDecayAlt.P.CutSE.norm_fsv_rd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:53:30.715177+00:00
-- url     : https://prove2.me/theorems/6c462034-8e94-5a1e-aa64-6fc9b9758e38
-- title:
--   Cut SE: norm fsv rd
-- statement:
--   The Cut SE construction uses the norm fsv rd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDBdd.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDBdd.lean#L11-L16

import Definitions.hex_b6.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERD
import Definitions.hex_b3.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDBdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.CutSE.norm_fsv_rd (s t : ℂ) : ‖fsv s t‖ = 1 := by sorry
