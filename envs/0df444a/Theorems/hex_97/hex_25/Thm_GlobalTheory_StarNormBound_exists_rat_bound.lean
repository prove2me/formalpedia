-- Prove2me | Theorems.hex_97.hex_25.Thm_GlobalTheory_StarNormBound_exists_rat_bound
-- name    : GlobalTheory.StarNormBound.exists_rat_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:12:47.350016+00:00
-- url     : https://prove2.me/theorems/9725d94d-7660-5067-bd6d-ff4030c123fb
-- title:
--   Star Norm Bound: exists rat bound
-- statement:
--   The Star Norm Bound construction uses the exists rat bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/ExistsStarNormLEOfIsCMField.lean#L84-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/ExistsStarNormLEOfIsCMField.lean#L84-L149

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStarNormLEOfIsCMField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField
open GlobalTheory
open GlobalTheory.StarNormBound
variable {E : Type} [Field E] [NumberField E] (σ : E ≃ₐ[ℚ] E)

theorem GlobalTheory.StarNormBound.exists_rat_bound (hσ : ∀ x, σ (σ x) = x) (hp : ∀ x, x ≠ 0 → 0 < Algebra.trace ℚ E (σ x * x))
    (x : E) : ∃ c : ℚ, (c : E) - σ x * x ∈ normSums σ := by sorry
