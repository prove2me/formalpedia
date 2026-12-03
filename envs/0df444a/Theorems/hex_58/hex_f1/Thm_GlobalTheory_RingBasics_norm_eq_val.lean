-- Prove2me | Theorems.hex_58.hex_f1.Thm_GlobalTheory_RingBasics_norm_eq_val
-- name    : GlobalTheory.RingBasics.norm_eq_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:32:29.829038+00:00
-- url     : https://prove2.me/theorems/58f14ead-8a05-5b3e-ae4b-ee1d17acfd93
-- title:
--   Ring Basics: norm eq val
-- statement:
--   The Ring Basics construction uses the norm eq val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L16-L17

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_84.hex_63.Thm_NormEqValuation_Bridge_RingBasics_norm_eq_val
import Theorems.hex_ce.hex_1d.Thm_SpanPowerIntegral_Bridge_RingBasics_SpanPowerIntegralLemmas_norm_eq_val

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

theorem GlobalTheory.RingBasics.norm_eq_val (x : ℂ_[p]) : ‖x‖ = ((Valued.v x : NNReal) : ℝ) := by sorry
