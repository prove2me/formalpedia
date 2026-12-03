-- Prove2me | Theorems.hex_7b.hex_e4.Thm_P2M_GlobalTheory_RingBasics__C_mul_9367b373af8b
-- name    : P2M_GlobalTheory_RingBasics__C_mul_9367b373af8b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:31:06.410007+00:00
-- url     : https://prove2.me/theorems/7be41152-131c-5f03-87f3-34c2e64c1a16
-- title:
--   P2 M Global Theory Ring Basics  C mul 9367b373af8b: P2 M Global Theory Ring Basics  C mul 9367b373af8b
-- statement:
--   The P2 M Global Theory Ring Basics  C mul 9367b373af8b construction uses the P2 M Global Theory Ring Basics  C mul 9367b373af8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L45-L46

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_d5.hex_ed.Thm_P2M_FrobeniusMulComplex_Bridge_RingBasics__C_mul_4ba57f474127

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
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_RingBasics__C_mul_9367b373af8b (g h : Per.Gq p) (x : ℂ_[p]) : Per.σC (g * h) x = Per.σC g (Per.σC h x) := by sorry

alias «GlobalTheory».«RingBasics».«σC_mul» := P2M_GlobalTheory_RingBasics__C_mul_9367b373af8b
