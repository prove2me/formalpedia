-- Prove2me | Theorems.hex_d5.hex_51.Thm_GlobalTheory_T_twisted_conj_fix_at
-- name    : GlobalTheory.T.twisted_conj_fix_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:33:59.191822+00:00
-- url     : https://prove2.me/theorems/d551ba80-82c9-5e29-be00-28335863f55d
-- title:
--   T: twisted conj fix at
-- statement:
--   The T construction uses the twisted conj fix at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjFixAtStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjFixAtStatement.lean#L6-L7

import Mathlib
import Definitions.hex_85.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjFixAt
import Definitions.hex_a0.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicOfRoot
import Definitions.hex_fd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjFixAtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twisted_conj_fix_at : GlobalTheory.Published.RayClassFieldSt → TwAdm → GlobalTheory.BigOn.Exp.TwConj.FixAt := by sorry
