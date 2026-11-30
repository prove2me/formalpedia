-- Prove2me | Theorems.hex_6f.hex_a6.Thm_GlobalTheory_T_quotientAverage_sum_index_fubini
-- name    : GlobalTheory.T.quotientAverage_sum_index_fubini
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:49:03.207956+00:00
-- url     : https://prove2.me/theorems/6fa66919-7b51-52ae-9b15-296d4a1a35a5
-- title:
--   T: quotient Average sum index fubini
-- statement:
--   The T construction uses the quotient Average sum index fubini property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotientAverageSumIndexFubiniStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotientAverageSumIndexFubiniStatement.lean#L6-L7

import Mathlib
import Definitions.hex_da.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageSumIndexFubini
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_86.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageSumIndexFubiniStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quotientAverage_sum_index_fubini : ∀ (E : Type) [Field E] [NumberField E] (ι κ : Type) [Fintype ι] [Fintype κ] (Φ : (ι ⊕ κ → Ad E) → ℂ), Per (ratV E (ι ⊕ κ)) Φ → avg (ratV E (ι ⊕ κ)) Φ = avg (ratV E ι) (fun x => avg (ratV E κ) (fun y => Φ (Sum.elim x y))) := by sorry
