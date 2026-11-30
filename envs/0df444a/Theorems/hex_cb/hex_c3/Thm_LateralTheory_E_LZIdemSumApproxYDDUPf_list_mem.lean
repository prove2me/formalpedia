-- Prove2me | Theorems.hex_cb.hex_c3.Thm_LateralTheory_E_LZIdemSumApproxYDDUPf_list_mem
-- name    : LateralTheory.E.LZIdemSumApproxYDDUPf.list_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:25:38.756261+00:00
-- url     : https://prove2.me/theorems/cbc34ceb-e71a-52ad-a01b-794c4166de6c
-- title:
--   LZIdem Sum Approx YDDUPf: list mem
-- statement:
--   The LZIdem Sum Approx YDDUPf construction uses the list mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZIdemSumApproxYDDUPf.lean#L146-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZIdemSumApproxYDDUPf.lean#L146-L157

import Definitions.hex_23.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApprox
import Definitions.hex_27.hex_39.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApproxYDDUPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.StandardEtaleChartsIdempotentGluing Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LZIdemSumApproxYDDUPf
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]
variable {A' : Type} [CommRing A'] [Algebra A' K] (φ : A' →+* A) (h : algebraMap A' K = (algebraMap A K).comp φ)
include h

theorem LateralTheory.E.LZIdemSumApproxYDDUPf.list_mem [IsLocalRing A'] (l : List (A × K)) (N : Submodule A' K)
    (h1 : ∀ p ∈ l, ∃ a' ∈ IsLocalRing.maximalIdeal A', φ a' = p.1) (h2 : ∀ p ∈ l, p.2 ∈ N) :
    (l.map fun p => p.1 • p.2).sum ∈ IsLocalRing.maximalIdeal A' • N := by sorry
