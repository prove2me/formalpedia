-- Prove2me | Theorems.hex_78.hex_a0.Thm_P2M_GlobalTheory_RingBasics__F_mul_190536e81fac
-- name    : P2M_GlobalTheory_RingBasics__F_mul_190536e81fac
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:31:32.744103+00:00
-- url     : https://prove2.me/theorems/78a055f1-b9fc-5d21-9194-779a0745454a
-- title:
--   P2 M Global Theory Ring Basics  F mul 190536e81fac: P2 M Global Theory Ring Basics  F mul 190536e81fac
-- statement:
--   The P2 M Global Theory Ring Basics  F mul 190536e81fac construction uses the P2 M Global Theory Ring Basics  F mul 190536e81fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L51-L52

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_61.hex_4c.Thm_P2M_FrobeniusTiltMul_Bridge_RingBasics__F_mul_abae509d5d1b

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

theorem P2M_GlobalTheory_RingBasics__F_mul_190536e81fac (g h : Per.Gq p) (x : Per.Fl p) : Per.σF (g * h) x = Per.σF g (Per.σF h x) := by sorry

alias «GlobalTheory».«RingBasics».«σF_mul» := P2M_GlobalTheory_RingBasics__F_mul_190536e81fac
