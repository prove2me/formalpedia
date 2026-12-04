-- Prove2me | Theorems.hex_70.hex_93.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_jfSmoothBuilt_of_rest
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.jfSmoothBuilt_of_rest
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:56:25.681329+00:00
-- url     : https://prove2.me/theorems/7093cf47-f75f-5817-9e02-074e08bf7bd2
-- title:
--   Smooth Transfer Regularity: jf Smooth Built of rest
-- statement:
--   The Smooth Transfer Regularity construction uses the jf Smooth Built of rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/JfSmoothBuiltOfRest.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/JfSmoothBuiltOfRest.lean#L20-L22

import Definitions.hex_83.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeAction0
import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_3e.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBasisHolds
import Definitions.hex_d4.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CayleyAlgebraicHolds
import Definitions.hex_86.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupVectorSpace
import Definitions.hex_47.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CayleySmoothnessHolds
import Definitions.hex_66.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDomainIsDomain
import Definitions.hex_ae.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeActionHolds
import Definitions.hex_d0.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftTypeActionHolds
import Definitions.hex_a3.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ClassicalToWeakSolution
import Definitions.hex_8f.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFixesTailCoords
import Definitions.hex_b3.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymbolLevi
import Definitions.hex_ea.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfRest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.jfSmoothBuilt_of_rest (hN : NDiff) (hP : GEqsPost) (hC : SmoothOfCoeffs) (hE : ChartEqs) (hR : EllRegW) :
    JfSmoothBuilt := by sorry
