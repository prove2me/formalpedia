-- Prove2me | Theorems.hex_62.hex_58.Thm_Formalism_FourierDecayAlt_P_CutMP_modelPlaceBuilt2_of_ssnRep
-- name    : Formalism.FourierDecayAlt.P.CutMP.modelPlaceBuilt2_of_ssnRep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T21:19:15.225385+00:00
-- url     : https://prove2.me/theorems/62587e8f-5003-53c9-8040-f6b503e5dea8
-- title:
--   Cut MP: model Place Built2 of ssn Rep
-- statement:
--   The Cut MP construction uses the model Place Built2 of ssn Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddDone.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddDone.lean#L26-L28

import Definitions.hex_17.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapShared
import Definitions.hex_ae.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnFinal
import Definitions.hex_4e.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnChainPf
import Definitions.hex_eb.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeom
import Definitions.hex_b3.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepDatumUnit
import Definitions.hex_6c.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGaugeLines
import Definitions.hex_e8.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoExists
import Definitions.hex_72.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddScalProof
import Definitions.hex_d0.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddOp
import Definitions.hex_14.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelPlaceBuilt2OfBdd
import Definitions.hex_ea.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddDone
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

theorem Formalism.FourierDecayAlt.P.CutMP.modelPlaceBuilt2_of_ssnRep (hJ : JfSmoothDS) (hG : Gauge.GC.GenTransfer) (h : JA.SSn.SSnRep) :
    Formalism.FourierDecayAlt.JCT.ModelPlaceBuilt2 := by sorry
