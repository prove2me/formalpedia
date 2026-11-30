-- Prove2me | Theorems.hex_b0.hex_2a.Thm_GlobalTheory_exists_extend_character_trivial_on_normal
-- name    : GlobalTheory.exists_extend_character_trivial_on_normal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:07:47.180952+00:00
-- url     : https://prove2.me/theorems/b02a4209-31d6-44b1-9cc7-ca37f8f99496
-- title:
--   Global Theory: exists extend character trivial on normal
-- statement:
--   The Global Theory construction uses the exists extend character trivial on normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsExtendCharacterTrivialOnNormal.lean#L19-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsExtendCharacterTrivialOnNormal.lean#L19-L43

import Mathlib
import Definitions.hex_97.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExtendCharacterTrivialOnNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_extend_character_trivial_on_normal {G M : Type} [Group G] [CommGroup M]
    (I Ik H : Subgroup G) (hH : H.Normal) (hdec : ∀ g ∈ I, ∃ s ∈ Ik, s⁻¹ * g ∈ H)
    (ψ : ↥Ik →* M) (hψ : ∀ s : ↥Ik, (s : G) ∈ H → ψ s = 1) :
    ∃ χ : ↥I →* M, ∀ (g : ↥I) (s : G) (hs : s ∈ Ik), s⁻¹ * (g : G) ∈ H → χ g = ψ ⟨s, hs⟩ := by sorry
