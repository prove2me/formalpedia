-- Prove2me | Theorems.hex_66.hex_aa.Thm_P2M_GlobalTheory_RingBasics__A_apply_a7d0145e67ac
-- name    : P2M_GlobalTheory_RingBasics__A_apply_a7d0145e67ac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:31:04.805155+00:00
-- url     : https://prove2.me/theorems/66aa346f-fa55-55b3-b561-14d822f38881
-- title:
--   P2 M Global Theory Ring Basics  A apply a7d0145e67ac: P2 M Global Theory Ring Basics  A apply a7d0145e67ac
-- statement:
--   The P2 M Global Theory Ring Basics  A apply a7d0145e67ac construction uses the P2 M Global Theory Ring Basics  A apply a7d0145e67ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L86-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L86-L87

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_7c.hex_85.Thm_P2M_FrobeniusApplyA_Bridge_RingBasics__A_apply_dfc57016e47f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.RingBasics
variable (l : ℕ) [Fact l.Prime]

theorem P2M_GlobalTheory_RingBasics__A_apply_a7d0145e67ac (x : Per.Ainf l) : Per.φA l x = WittVector.frobenius x := by sorry

alias «GlobalTheory».«RingBasics».«φA_apply» := P2M_GlobalTheory_RingBasics__A_apply_a7d0145e67ac
