-- Prove2me | Theorems.hex_88.hex_a2.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_jAFFStable_of_adjComm
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.FFS.jAFFStable_of_adjComm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:34:24.2146+00:00
-- url     : https://prove2.me/theorems/88a2736c-f929-541b-ac2c-1efe990ecfca
-- title:
--   FFS: j AFFStable of adj Comm
-- statement:
--   The FFS construction uses the j AFFStable of adj Comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAFFStableOfAdj.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAFFStableOfAdj.lean#L10-L11

import Definitions.hex_12.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAsm
import Definitions.hex_a9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableGerm
import Definitions.hex_ca.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableLoc
import Definitions.hex_98.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableEquivOps
import Definitions.hex_e6.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableOfAdj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.FFS
open Formalism.FourierDecayAlt.P.CutMP.JA

theorem Formalism.FourierDecayAlt.P.CutMP.JA.FFS.jAFFStable_of_adjComm (hA : AdjComm) : JAFFStable := by sorry
