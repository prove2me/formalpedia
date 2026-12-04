-- Prove2me | Theorems.hex_76.hex_55.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_adjoint_commutation_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.FFS.adjoint_commutation_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:50:54.031881+00:00
-- url     : https://prove2.me/theorems/7655493d-de7a-50f8-b899-7db04244bf66
-- title:
--   FFS: adjoint commutation holds
-- statement:
--   The FFS construction uses the adjoint commutation holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAFFStableAdjComm.lean#L7-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAFFStableAdjComm.lean#L7-L7

import Definitions.hex_64.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjFund
import Definitions.hex_8c.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjCont
import Definitions.hex_fd.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjInt
import Definitions.hex_60.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.FFS

theorem Formalism.FourierDecayAlt.P.CutMP.JA.FFS.adjoint_commutation_holds : AdjComm := by sorry
