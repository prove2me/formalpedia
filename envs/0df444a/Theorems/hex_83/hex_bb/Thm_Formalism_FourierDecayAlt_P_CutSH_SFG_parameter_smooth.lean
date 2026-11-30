-- Prove2me | Theorems.hex_83.hex_bb.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_parameter_smooth
-- name    : Formalism.FourierDecayAlt.P.CutSH.SFG.parameter_smooth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:14:23.982614+00:00
-- url     : https://prove2.me/theorems/83bbffc4-5410-58c1-8791-163b180e3edb
-- title:
--   SFG: parameter smooth
-- statement:
--   The SFG construction uses the parameter smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHSFGParamSmooth.lean#L81-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHSFGParamSmooth.lean#L81-L105

import Definitions.hex_34.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFG
import Definitions.hex_79.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGParamSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff Convolution
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH Formalism.FourierDecayAlt.P.CutSH.SFG

theorem Formalism.FourierDecayAlt.P.CutSH.SFG.parameter_smooth : ParamSmooth := by sorry
