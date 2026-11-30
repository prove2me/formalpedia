-- Prove2me | Theorems.hex_54.hex_35.Thm_GlobalTheory_CycFr_TraceOnePlusX_factorial_mul_choose
-- name    : GlobalTheory.CycFr.TraceOnePlusX.factorial_mul_choose
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:19:13.387862+00:00
-- url     : https://prove2.me/theorems/543577bf-3bb1-5f1f-b449-cee83b96f180
-- title:
--   Trace One Plus X: factorial mul choose
-- statement:
--   The Trace One Plus X construction uses the factorial mul choose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AssociatedTraceAndLvlDvd.lean#L103-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AssociatedTraceAndLvlDvd.lean#L103-L106

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.CycFr
open GlobalTheory GlobalTheory.CycFr GlobalTheory.CycFr.TraceOnePlusX
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CycFr.TraceOnePlusX.factorial_mul_choose (c : ℤ_[l]) (k : ℕ) :
    (k.factorial : ℤ_[l]) * Ring.choose c k = (descPochhammer ℤ_[l] k).eval c := by sorry
