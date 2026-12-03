-- Prove2me | Theorems.hex_6e.hex_0a.Thm_GlobalTheory_RingBasics_isUnit_nat
-- name    : GlobalTheory.RingBasics.isUnit_nat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:30:34.615484+00:00
-- url     : https://prove2.me/theorems/6e0a26db-1c1b-5132-8c7f-2241cb4d19de
-- title:
--   Ring Basics: is Unit nat
-- statement:
--   The Ring Basics construction uses the is Unit nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L95-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L95-L96

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_b9.hex_36.Thm_NatIsUnit_Bridge_RingBasics_isUnit_nat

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

theorem GlobalTheory.RingBasics.isUnit_nat (n : ℕ) (hn : n ≠ 0) : IsUnit ((n : ℕ) : Per.AinfP l) := by sorry
