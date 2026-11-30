-- Prove2me | Theorems.hex_53.hex_d2.Thm_GlobalTheory_PowerSumDiv_exists_one_le_norm_psum_multiset
-- name    : GlobalTheory.PowerSumDiv.exists_one_le_norm_psum_multiset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:01:42.653425+00:00
-- url     : https://prove2.me/theorems/53d2a95c-cf97-4f54-b2a6-05c6fae06e0f
-- title:
--   Power Sum Div: exists one le norm psum multiset
-- statement:
--   The Power Sum Div construction uses the exists one le norm psum multiset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOneLeNormPsumMultiset.lean#L79-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOneLeNormPsumMultiset.lean#L79-L91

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

theorem GlobalTheory.PowerSumDiv.exists_one_le_norm_psum_multiset (A : Multiset ℂ) (hA : 1 ≤ Multiset.card A) (h : ‖A.prod‖ = 1) :
    ∃ r, 1 ≤ r ∧ r ≤ Multiset.card A ∧ 1 ≤ ‖(A.map (· ^ r)).sum‖ := by sorry
