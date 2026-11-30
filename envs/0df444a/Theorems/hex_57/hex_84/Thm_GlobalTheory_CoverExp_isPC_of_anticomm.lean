-- Prove2me | Theorems.hex_57.hex_84.Thm_GlobalTheory_CoverExp_isPC_of_anticomm
-- name    : GlobalTheory.CoverExp.isPC_of_anticomm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:36:04.686433+00:00
-- url     : https://prove2.me/theorems/57846a8a-7d12-500a-acfd-4bd99ed51919
-- title:
--   Cover Exp: is PC of anticomm
-- statement:
--   The Cover Exp construction uses the is PC of anticomm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverUpqClosureExpTopAndCartan.lean#L76-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverUpqClosureExpTopAndCartan.lean#L76-L86

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_7e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverUpqClosureExpTopAndCartan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.RealPar Matrix
open GlobalTheory GlobalTheory.CoverExp
variable {p q : ℕ}

theorem GlobalTheory.CoverExp.isPC_of_anticomm {X : Mat p q} (h : X * Jm p q = -(Jm p q * X)) : IsPC X := by sorry
