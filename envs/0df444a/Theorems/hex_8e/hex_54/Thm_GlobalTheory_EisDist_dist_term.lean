-- Prove2me | Theorems.hex_8e.hex_54.Thm_GlobalTheory_EisDist_dist_term
-- name    : GlobalTheory.EisDist.dist_term
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:35.52046+00:00
-- url     : https://prove2.me/theorems/8e54260c-4a0c-5fc6-8c22-a405186d83b7
-- title:
--   Eis Dist: dist term
-- statement:
--   The Eis Dist construction uses the dist term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L324-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L324-L339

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

theorem GlobalTheory.EisDist.dist_term (p M : ℕ) {K : Type} [Field K] (ζ : K) (hζ : IsPrimitiveRoot ζ (p * M)) (hp : 0 < p)
    (hM : 0 < M) (A a₁ a₂ d : ℤ) (X : K) :
    ∑ i₁ ∈ range p, ∑ i₂ ∈ range p,
      (if A ≡ a₁ + M * i₁ [ZMOD ((p * M : ℕ) : ℤ)] then X * ζ ^ ((a₂ + M * i₂) * d) else 0) =
      if (p : ℤ) ∣ d then (p : K) * (if A ≡ a₁ [ZMOD M] then X * ζ ^ (a₂ * d) else 0) else 0 := by sorry
