-- Prove2me | Theorems.hex_cd.hex_ef.Thm_GlobalTheory_vanish_on_hyperplane_of_vanish_off_others
-- name    : GlobalTheory.vanish_on_hyperplane_of_vanish_off_others
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:43:23.120798+00:00
-- url     : https://prove2.me/theorems/cdefa61d-5240-4d9c-8a15-56d375cb291e
-- title:
--   Global Theory: vanish on hyperplane of vanish off others
-- statement:
--   The Global Theory construction uses the vanish on hyperplane of vanish off others property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousVanishingHyperplaneExtend.lean#L9-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousVanishingHyperplaneExtend.lean#L9-L41

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_e2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousVanishingHyperplaneExtend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory

theorem GlobalTheory.vanish_on_hyperplane_of_vanish_off_others :
    ∀ {k : ℕ} (b : A0 k) (L : Finset (A0 k)) (N : A0 k → ℂ), Continuous N → (∀ b' ∈ L, ∀ r : ℝ, b' ≠ r • b) →
  (∀ x, ⟪x, b⟫_ℝ = 0 → (∀ b' ∈ L, ⟪x, b'⟫_ℝ ≠ 0) → N x = 0) → ∀ x, ⟪x, b⟫_ℝ = 0 → N x = 0 := by sorry
