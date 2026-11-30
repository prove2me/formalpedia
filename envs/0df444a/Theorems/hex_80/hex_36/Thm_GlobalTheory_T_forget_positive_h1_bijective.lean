-- Prove2me | Theorems.hex_80.hex_36.Thm_GlobalTheory_T_forget_positive_h1_bijective
-- name    : GlobalTheory.T.forget_positive_h1_bijective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:06:36.145152+00:00
-- url     : https://prove2.me/theorems/80362461-ce0a-5378-a1d4-904618cbedb2
-- title:
--   T: forget positive h1 bijective
-- statement:
--   The T construction uses the forget positive h1 bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ForgetPositiveH1BijectiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ForgetPositiveH1BijectiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForgetPositiveH1Bijective
import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_cb.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForgetPositiveH1BijectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.forget_positive_h1_bijective : ∀ (C : Type 1) [Category.{0} C] (K : Cx C), K.M1.Ac0 → K.M1.Ac1 → K.M2.Ac0 → Function.Bijective K.fnMap.h1 := by sorry
