-- Prove2me | Theorems.hex_5f.hex_19.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_model_place_built_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.model_place_built_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:09:44.546069+00:00
-- url     : https://prove2.me/theorems/5f19470f-cde5-5151-b9c9-8c475fd92d58
-- title:
--   Smooth Transfer Regularity: model place built holds
-- statement:
--   The Smooth Transfer Regularity construction uses the model place built holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TransferSmoothAtBuiltPlace.lean#L9-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TransferSmoothAtBuiltPlace.lean#L9-L9

import Definitions.hex_6b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfCapJoints
import Definitions.hex_15.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SinglePairFinsuppEqIff
import Definitions.hex_c9.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSmoothAtBuiltPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.model_place_built_holds : Formalism.FourierDecayAlt.JCT.ModelPlaceBuilt2 := by sorry
