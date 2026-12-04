-- Prove2me | Theorems.hex_89.hex_fb.Thm_GlobalTheory_JSW_SpanModel_smoothSpan_le_mspan
-- name    : GlobalTheory.JSW.SpanModel.smoothSpan_le_mspan
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:28.777261+00:00
-- url     : https://prove2.me/theorems/89fb0c7e-d341-5bb3-8fdb-07cca74d734c
-- title:
--   Span Model: smooth Span le mspan
-- statement:
--   The Span Model construction uses the smooth Span le mspan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SmoothSpanLeMspan.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SmoothSpanLeMspan.lean#L42-L45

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

theorem GlobalTheory.JSW.SpanModel.smoothSpan_le_mspan (π : CuspSub E a) : smoothSpan π ≤ mspan π := by sorry
