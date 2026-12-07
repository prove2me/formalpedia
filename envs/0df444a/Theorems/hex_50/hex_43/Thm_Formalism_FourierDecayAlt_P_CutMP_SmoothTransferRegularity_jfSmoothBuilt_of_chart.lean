-- Prove2me | Theorems.hex_50.hex_43.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_jfSmoothBuilt_of_chart
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.jfSmoothBuilt_of_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:00:22.956886+00:00
-- url     : https://prove2.me/theorems/50439333-62cd-5839-b642-57a154609e71
-- title:
--   Smooth Transfer Regularity: jf Smooth Built of chart
-- statement:
--   The Smooth Transfer Regularity construction uses the jf Smooth Built of chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ModelPlaceBuilt2OfPublished.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ModelPlaceBuilt2OfPublished.lean#L11-L12

import Definitions.hex_ea.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfRest
import Definitions.hex_6b.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NilpotentDerivative
import Definitions.hex_7f.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothOfCoefficientsHolds
import Definitions.hex_9c.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupEquationsPostHolds
import Definitions.hex_ad.hex_db.Def_Formalism_PeriodIntegrals_EllipticRegularity2
import Definitions.hex_7e.hex_c7.Def_Formalism_UnipotentAdelicQuotients_EllipticRegularity_Moments
import Definitions.hex_ec.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRSSnRep
import Definitions.hex_d6.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelPlaceBuilt2OfPublished
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.jfSmoothBuilt_of_chart (hE : ChartEqs) (hR : EllRegW) : JfSmoothBuilt := by sorry
