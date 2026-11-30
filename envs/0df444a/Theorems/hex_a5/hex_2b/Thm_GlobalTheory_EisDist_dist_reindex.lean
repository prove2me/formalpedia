-- Prove2me | Theorems.hex_a5.hex_2b.Thm_GlobalTheory_EisDist_dist_reindex
-- name    : GlobalTheory.EisDist.dist_reindex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:12.429877+00:00
-- url     : https://prove2.me/theorems/a52beed9-cfa7-40e6-a6b9-7636938e0669
-- title:
--   Eis Dist: dist reindex
-- statement:
--   The Eis Dist construction uses the dist reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L234-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L234-L304

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisDist

theorem GlobalTheory.EisDist.dist_reindex (p M j : ℕ) (hp : 0 < p) {K : Type} [Field K] [CharZero K] (ζ : K) (hM : 0 < M)
    (hj : 1 ≤ j) (a₁ a₂ : ℤ) (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (if (p : ℤ) ∣ (d : ℤ) then (p : K) *
      ((if ((n / d : ℕ) : ℤ) ≡ a₁ [ZMOD M] then (((n / d : ℕ) : K) / ((p * M : ℕ) : K)) ^ (j - 1) * ζ ^ (a₂ * d) else 0) -
       (if -((n / d : ℕ) : ℤ) ≡ a₁ [ZMOD M] then (-(((n / d : ℕ) : K) / ((p * M : ℕ) : K))) ^ (j - 1) * ζ ^ (-(a₂ * d)) else 0))
      else 0) =
    (p : K) ^ ((2 : ℤ) - j) * (if p ∣ n then coefPos j M (ζ ^ p) a₁ a₂ (n / p) else 0) := by sorry
