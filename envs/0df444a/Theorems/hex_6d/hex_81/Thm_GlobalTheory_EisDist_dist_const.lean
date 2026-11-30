-- Prove2me | Theorems.hex_6d.hex_81.Thm_GlobalTheory_EisDist_dist_const
-- name    : GlobalTheory.EisDist.dist_const
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:53:20.727008+00:00
-- url     : https://prove2.me/theorems/6d810a76-260f-51fc-860f-104fcaa12409
-- title:
--   Eis Dist: dist const
-- statement:
--   The Eis Dist construction uses the dist const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L362-L442
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L362-L442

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

theorem GlobalTheory.EisDist.dist_const (p M j : ℕ) (hp : 0 < p) {K : Type} [Field K] [CharZero K] (ζ : K)
    (hζ : IsPrimitiveRoot ζ (p * M)) (hM : 0 < M) (a₁ a₂ : ℤ)
    (hx : ¬ ((M : ℤ) ∣ a₁ ∧ (M : ℤ) ∣ a₂)) :
    ∑ i₁ ∈ range p, ∑ i₂ ∈ range p, const0 j (p * M) ζ (a₁ + M * i₁) (a₂ + M * i₂) =
      (p : K) ^ ((2 : ℤ) - j) * const0 j M (ζ ^ p) a₁ a₂ := by sorry
