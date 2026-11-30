-- Prove2me | Theorems.hex_9f.hex_a8.Thm_GlobalTheory_PowerSumDiv_norm_eval_esymm_le
-- name    : GlobalTheory.PowerSumDiv.norm_eval_esymm_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:01:14.541638+00:00
-- url     : https://prove2.me/theorems/9fa8695f-cf08-51b6-946d-6f5859f4a51f
-- title:
--   Power Sum Div: norm eval esymm le
-- statement:
--   The Power Sum Div construction uses the norm eval esymm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOneLeNormPsumMultiset.lean#L18-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOneLeNormPsumMultiset.lean#L18-L55

import Mathlib
import Definitions.hex_ee.hex_fa.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_TendstoPrimeIdealZetaSumUniv
import Definitions.hex_60.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOneLeNormPsumMultiset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MvPolynomial
open GlobalTheory GlobalTheory.PowerSumDiv
variable {σ : Type} [Fintype σ]

theorem GlobalTheory.PowerSumDiv.norm_eval_esymm_le (f : σ → ℂ) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1)
    (hp : ∀ r, 1 ≤ r → r ≤ Fintype.card σ → ‖∑ i, f i ^ r‖ ≤ c) :
    ∀ k, 1 ≤ k → k ≤ Fintype.card σ → ‖MvPolynomial.eval f (esymm σ ℂ k)‖ ≤ c := by sorry
