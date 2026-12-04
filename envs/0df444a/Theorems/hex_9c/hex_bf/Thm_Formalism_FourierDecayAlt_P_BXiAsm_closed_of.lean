-- Prove2me | Theorems.hex_9c.hex_bf.Thm_Formalism_FourierDecayAlt_P_BXiAsm_closed_of
-- name    : Formalism.FourierDecayAlt.P.BXiAsm.closed_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:18:06.251419+00:00
-- url     : https://prove2.me/theorems/9cbf1c8b-5d41-5929-942b-5f926013c2bb
-- title:
--   BXi Asm: closed of
-- statement:
--   The BXi Asm construction uses the closed of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BXiAsm.lean#L7-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BXiAsm.lean#L7-L7

import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_9e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsAuxiliaryXi
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.BXiAsm
open Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2

theorem Formalism.FourierDecayAlt.P.BXiAsm.closed_of (hX : XiExists) : LemmaBClosed := by sorry
