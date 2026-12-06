-- Prove2me | Theorems.hex_86.hex_8a.Thm_Formalism_FourierDecayAlt_P_CutMP_modelPlaceBuilt2_of_bdd
-- name    : Formalism.FourierDecayAlt.P.CutMP.modelPlaceBuilt2_of_bdd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:13:00.93449+00:00
-- url     : https://prove2.me/theorems/868a682c-7541-5268-b9ee-7f4f98557956
-- title:
--   Cut MP: model Place Built2 of bdd
-- statement:
--   The Cut MP construction uses the model Place Built2 of bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ModelPlaceBuilt2OfBdd.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ModelPlaceBuilt2OfBdd.lean#L6-L8

import Definitions.hex_ec.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelPlaceBuilt2OfHat
import Definitions.hex_d3.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatOpRFinal
import Definitions.hex_14.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelPlaceBuilt2OfBdd
import Theorems.hex_87.hex_e9.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdE_hG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP

theorem Formalism.FourierDecayAlt.P.CutMP.modelPlaceBuilt2_of_bdd (hJ : JfSmoothDS) (hG : Gauge.GC.GenTransfer) (hBdd : JA.JABddOpQQ) :
    Formalism.FourierDecayAlt.JCT.ModelPlaceBuilt2 := by sorry
