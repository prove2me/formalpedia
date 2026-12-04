-- Prove2me | Theorems.hex_78.hex_24.Thm_GlobalTheory_JSW_SpanModel_colConv_integrable
-- name    : GlobalTheory.JSW.SpanModel.colConv_integrable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:50:50.47554+00:00
-- url     : https://prove2.me/theorems/782452b1-d42b-5bcb-ab42-cb19f532afef
-- title:
--   Span Model: col Conv integrable
-- statement:
--   The Span Model construction uses the col Conv integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SmoothSpanLeMspan.lean#L76-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SmoothSpanLeMspan.lean#L76-L154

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

theorem GlobalTheory.JSW.SpanModel.colConv_integrable (π : CuspSub E a) {φ : Sm E a} (hφ : φ ∈ π.V) (g : GA E a) (r : ℕ)
    (f : SchwartzMap (Fin a → Cinf E) ℂ) :
    Integrable (fun x => f x * φ.1 (g * infGL E a (colU r x))) := by sorry
