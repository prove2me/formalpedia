-- Prove2me | Theorems.hex_b1.hex_b4.Thm_GlobalTheory_PowerSumDiv_eval_psum
-- name    : GlobalTheory.PowerSumDiv.eval_psum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:01:30.416539+00:00
-- url     : https://prove2.me/theorems/b1b473ed-7595-4cce-95c8-0fff8b7cfcd7
-- title:
--   Power Sum Div: eval psum
-- statement:
--   The Power Sum Div construction uses the eval psum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOneLeNormPsumMultiset.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOneLeNormPsumMultiset.lean#L15-L16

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

theorem GlobalTheory.PowerSumDiv.eval_psum (f : σ → ℂ) (r : ℕ) : MvPolynomial.eval f (psum σ ℂ r) = ∑ i, f i ^ r := by sorry
