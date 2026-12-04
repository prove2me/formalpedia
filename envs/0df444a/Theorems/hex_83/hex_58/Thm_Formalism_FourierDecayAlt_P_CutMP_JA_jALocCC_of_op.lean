-- Prove2me | Theorems.hex_83.hex_58.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_jALocCC_of_op
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.jALocCC_of_op
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:33:32.630481+00:00
-- url     : https://prove2.me/theorems/835844e1-4965-5ea7-99c4-d306229d0730
-- title:
--   JA: j ALoc CC of op
-- statement:
--   The JA construction uses the j ALoc CC of op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJALocDone.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJALocDone.lean#L9-L10

import Definitions.hex_1f.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocPhi
import Definitions.hex_2a.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocAdd
import Definitions.hex_42.hex_3f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalSquareIntegrableTransfer
import Definitions.hex_c7.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocDone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA

theorem Formalism.FourierDecayAlt.P.CutMP.JA.jALocCC_of_op (h2 : JALocOp) (h3 : JALocAdj) : JALocCC := by sorry
