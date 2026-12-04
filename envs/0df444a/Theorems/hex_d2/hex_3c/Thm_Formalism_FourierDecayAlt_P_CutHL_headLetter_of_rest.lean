-- Prove2me | Theorems.hex_d2.hex_3c.Thm_Formalism_FourierDecayAlt_P_CutHL_headLetter_of_rest
-- name    : Formalism.FourierDecayAlt.P.CutHL.headLetter_of_rest
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:49:19.30406+00:00
-- url     : https://prove2.me/theorems/d23c3132-d0b6-5154-b695-4eb666cdf9dd
-- title:
--   Cut HL: head Letter of rest
-- statement:
--   The Cut HL construction uses the head Letter of rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLAsm.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLAsm.lean#L6-L9

import Definitions.hex_7f.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLNf
import Definitions.hex_db.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLFrozen
import Definitions.hex_83.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLAsm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL

theorem Formalism.FourierDecayAlt.P.CutHL.headLetter_of_rest (hL : LeftActionRuleAtBasePoint) (hT : TorusDirectionAtBasePoint) (hSL : ConjugateActionRuleAtBasePoint) (hST : ConjugateTorusDirectionAtBasePoint)
    (hPP : PlusPosOfParts) (hPZ : PlusZeroOfParts) (hMP : MinusPosOfParts) (hMZ : MinusZeroOfParts) :
    LevelPointCoordinates.HeadLetter := by sorry
