-- Prove2me | Theorems.hex_5d.hex_91.Thm_GlobalTheory_JSW_SpanModel_colU_zero
-- name    : GlobalTheory.JSW.SpanModel.colU_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:50:49.933612+00:00
-- url     : https://prove2.me/theorems/5d9158fe-868c-5828-986f-fc038155bdd9
-- title:
--   Span Model: col U zero
-- statement:
--   The Span Model construction uses the col U zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SmoothSpanLeMspan.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SmoothSpanLeMspan.lean#L14-L16

import Mathlib
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_dc.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothSpanLeMspan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.SpanModel
open GlobalTheory.CuspRep GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.JSW.SpanModel.colU_zero (r : ℕ) : colU (E := E) (a := a) r 0 = 1 := by sorry
