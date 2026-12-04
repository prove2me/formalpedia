-- Prove2me | Theorems.hex_ac.hex_5b.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_elliptic_regularity_weighted
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.elliptic_regularity_weighted
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:32:28.55751+00:00
-- url     : https://prove2.me/theorems/ac5bf045-e6ed-5b89-a0c0-5dd55601beca
-- title:
--   Smooth Transfer Regularity: elliptic regularity weighted
-- statement:
--   The Smooth Transfer Regularity construction uses the elliptic regularity weighted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEllRegW.lean#L6-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEllRegW.lean#L6-L6

import Definitions.hex_04.hex_05.Def_Formalism_UnipotentAdelicQuotients_EllRegCheck
import Definitions.hex_bb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEllRegBridge
import Definitions.hex_b2.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEllRegW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.elliptic_regularity_weighted : EllRegW := by sorry
