-- Prove2me | Theorems.hex_9f.hex_cd.Thm_Formalism_FourierDecayAlt_P_CutSE_thmPActualCpt_of_leaves
-- name    : Formalism.FourierDecayAlt.P.CutSE.thmPActualCpt_of_leaves
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:34:43.119542+00:00
-- url     : https://prove2.me/theorems/9fcd76d1-40cf-52cc-a46a-b9c248c0c125
-- title:
--   Cut SE: thm PActual Cpt of leaves
-- statement:
--   The Cut SE construction uses the thm PActual Cpt of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSETopHer.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSETopHer.lean#L13-L15

import Definitions.hex_ad.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSETop
import Definitions.hex_72.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEDecayAsm
import Definitions.hex_b9.hex_21.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEWaveOutJ
import Definitions.hex_0e.hex_c5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSESiteOpsC
import Definitions.hex_d5.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPCompactOfStepSquare
import Definitions.hex_43.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSETopHer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE

theorem Formalism.FourierDecayAlt.P.CutSE.thmPActualCpt_of_leaves (hO : OneLetterDens) (hS : DensSmoothCls) (hR : RadDecay) :
    Formalism.FourierDecayAlt.P5.ThmPActualCpt := by sorry
