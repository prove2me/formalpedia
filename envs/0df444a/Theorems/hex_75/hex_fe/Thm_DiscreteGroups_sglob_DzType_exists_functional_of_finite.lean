-- Prove2me | Theorems.hex_75.hex_fe.Thm_DiscreteGroups_sglob_DzType_exists_functional_of_finite
-- name    : DiscreteGroups.sglob.DzType.exists_functional_of_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:27:41.403907+00:00
-- url     : https://prove2.me/theorems/75fe49c9-32f5-449d-ba3f-0eb0f6a304da
-- title:
--   Dz Type: exists functional of finite
-- statement:
--   The Dz Type construction uses the exists functional of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenLin.lean#L5-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenLin.lean#L5-L47

import Mathlib
import Definitions.hex_e6.hex_94.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType

theorem DiscreteGroups.sglob.DzType.exists_functional_of_finite {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ G X) (N : Set G) (θ : G → ℂ) (v : X)
    (h : ∀ F : Finset G, (↑F ⊆ N) →
      ∃ Λ : Module.Dual ℂ X, (∀ u ∈ F, ∀ x, Λ (ρ u x) = θ u * Λ x) ∧ Λ v ≠ 0) :
    ∃ l : Module.Dual ℂ X, (∀ u ∈ N, ∀ x, l (ρ u x) = θ u * l x) ∧ l v ≠ 0 := by sorry
