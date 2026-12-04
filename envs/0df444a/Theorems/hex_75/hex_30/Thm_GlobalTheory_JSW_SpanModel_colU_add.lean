-- Prove2me | Theorems.hex_75.hex_30.Thm_GlobalTheory_JSW_SpanModel_colU_add
-- name    : GlobalTheory.JSW.SpanModel.colU_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:50:44.653099+00:00
-- url     : https://prove2.me/theorems/75307a88-2698-5659-8831-f000203765c2
-- title:
--   Span Model: col U add
-- statement:
--   The Span Model construction uses the col U add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SmoothSpanLeMspan.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SmoothSpanLeMspan.lean#L18-L35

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

theorem GlobalTheory.JSW.SpanModel.colU_add (r : ℕ) (x y : Fin a → Cinf E) : colU r (x + y) = colU r x * colU r y := by sorry
