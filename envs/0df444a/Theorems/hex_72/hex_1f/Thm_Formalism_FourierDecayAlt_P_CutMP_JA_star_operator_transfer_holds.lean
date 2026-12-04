-- Prove2me | Theorems.hex_72.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_star_operator_transfer_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.star_operator_transfer_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:19:20.92037+00:00
-- url     : https://prove2.me/theorems/721f0974-a21e-58eb-8ad5-78c4558a2062
-- title:
--   JA: star operator transfer holds
-- statement:
--   The JA construction uses the star operator transfer holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOp.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOp.lean#L16-L16

import Definitions.hex_32.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpOfPair
import Definitions.hex_b7.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStable
import Definitions.hex_47.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLAsm
import Definitions.hex_db.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLExhAll
import Definitions.hex_06.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACSmooth
import Definitions.hex_9e.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLLocal
import Definitions.hex_f4.hex_3c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLJCommC
import Definitions.hex_b2.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportInClassGeneral
import Definitions.hex_ba.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA

theorem Formalism.FourierDecayAlt.P.CutMP.JA.star_operator_transfer_holds : JAStarOp := by sorry
