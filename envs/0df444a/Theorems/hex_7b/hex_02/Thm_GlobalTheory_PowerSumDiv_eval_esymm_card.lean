-- Prove2me | Theorems.hex_7b.hex_02.Thm_GlobalTheory_PowerSumDiv_eval_esymm_card
-- name    : GlobalTheory.PowerSumDiv.eval_esymm_card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:01:15.956864+00:00
-- url     : https://prove2.me/theorems/7b02be95-dfe8-5d9e-809f-0d94a6e5b609
-- title:
--   Power Sum Div: eval esymm card
-- statement:
--   The Power Sum Div construction uses the eval esymm card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOneLeNormPsumMultiset.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOneLeNormPsumMultiset.lean#L10-L13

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

theorem GlobalTheory.PowerSumDiv.eval_esymm_card (f : σ → ℂ) :
    MvPolynomial.eval f (esymm σ ℂ (Fintype.card σ)) = ∏ i, f i := by sorry
