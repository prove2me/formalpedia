-- Prove2me | Theorems.hex_c6.hex_89.Thm_Formalism_FourierDecayAlt_P_CutMP_modelPlaceBuilt2_of_hat
-- name    : Formalism.FourierDecayAlt.P.CutMP.modelPlaceBuilt2_of_hat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:46:47.529549+00:00
-- url     : https://prove2.me/theorems/c68921ed-dcfa-5e9b-bd09-2fcd2f87c79e
-- title:
--   Cut MP: model Place Built2 of hat
-- statement:
--   The Cut MP construction uses the model Place Built2 of hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ModelPlaceBuilt2OfHat.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ModelPlaceBuilt2OfHat.lean#L8-L10

import Definitions.hex_c2.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTop
import Definitions.hex_98.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDQQAsm
import Definitions.hex_e7.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JAdjTrQQOfThree
import Definitions.hex_ba.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp
import Definitions.hex_ec.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelPlaceBuilt2OfHat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP

theorem Formalism.FourierDecayAlt.P.CutMP.modelPlaceBuilt2_of_hat (hJ : JfSmoothDS) (hG : Gauge.GC.GenTransfer)
    (hHat : JDHatOpQQ) (hBdd : JA.JABddOpQQ) : Formalism.FourierDecayAlt.JCT.ModelPlaceBuilt2 := by sorry
