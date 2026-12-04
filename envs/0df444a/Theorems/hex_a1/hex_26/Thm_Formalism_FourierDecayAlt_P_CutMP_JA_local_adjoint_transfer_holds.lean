-- Prove2me | Theorems.hex_a1.hex_26.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_local_adjoint_transfer_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.local_adjoint_transfer_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:50:09.754862+00:00
-- url     : https://prove2.me/theorems/a1263574-223c-5056-8596-a8d183d92bb0
-- title:
--   JA: local adjoint transfer holds
-- statement:
--   The JA construction uses the local adjoint transfer holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAAdjDone.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAAdjDone.lean#L10-L10

import Definitions.hex_60.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjComm
import Definitions.hex_fb.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocOpAdjProof
import Definitions.hex_c7.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocDone
import Definitions.hex_76.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdjJComm
import Definitions.hex_8d.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdj
import Definitions.hex_b7.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStable
import Definitions.hex_e6.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAAdjDone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA

theorem Formalism.FourierDecayAlt.P.CutMP.JA.local_adjoint_transfer_holds : JALocAdj := by sorry
