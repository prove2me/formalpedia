-- Prove2me | Theorems.hex_d7.hex_90.Thm_LateralTheory_E_LZIdemSumApproxYDDUPf_adj_sub
-- name    : LateralTheory.E.LZIdemSumApproxYDDUPf.adj_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:25:35.933148+00:00
-- url     : https://prove2.me/theorems/d7909880-d3a6-55f4-bec0-980ab84a1580
-- title:
--   LZIdem Sum Approx YDDUPf: adj sub
-- statement:
--   The LZIdem Sum Approx YDDUPf construction uses the adj sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZIdemSumApproxYDDUPf.lean#L124-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZIdemSumApproxYDDUPf.lean#L124-L130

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

theorem LateralTheory.E.LZIdemSumApproxYDDUPf.adj_sub (S : Subalgebra A K) (s : Set K) (hs : s ⊆ S) : ∀ x ∈ Algebra.adjoin A' s, x ∈ S := by sorry
