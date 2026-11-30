-- Prove2me | Theorems.hex_7d.hex_e3.Thm_GlobalTheory_CycFr_TraceOnePlusX_isUnit_sum_choose
-- name    : GlobalTheory.CycFr.TraceOnePlusX.isUnit_sum_choose
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:19:22.5256+00:00
-- url     : https://prove2.me/theorems/7de3841d-d497-476d-b07a-2d246c4ba65f
-- title:
--   Trace One Plus X: is Unit sum choose
-- statement:
--   The Trace One Plus X construction uses the is Unit sum choose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AssociatedTraceAndLvlDvd.lean#L125-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AssociatedTraceAndLvlDvd.lean#L125-L141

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

theorem GlobalTheory.CycFr.TraceOnePlusX.isUnit_sum_choose (D : Finset ℤ_[l]ˣ) (hl : l ≠ 2) (hc : D.card = l - 1)
    (hD : ∀ δ ∈ D, IsOfFinOrder δ) : IsUnit (∑ δ ∈ D, Ring.choose (δ : ℤ_[l]) (l - 1)) := by sorry
