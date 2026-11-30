-- Prove2me | Theorems.hex_ae.hex_65.Thm_DiscreteGroups_sglob_DzCliff_eq_top_of_stable
-- name    : DiscreteGroups.sglob.DzCliff.eq_top_of_stable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:06:49.875589+00:00
-- url     : https://prove2.me/theorems/ae654051-de51-4f98-8acc-0f8a95ba15da
-- title:
--   Dz Cliff: eq top of stable
-- statement:
--   The Dz Cliff construction uses the eq top of stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzCliff.lean#L59-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzCliff.lean#L59-L64

import Mathlib
import Definitions.hex_44.hex_7d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzCliff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Polynomial
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzCliff
variable {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem DiscreteGroups.sglob.DzCliff.eq_top_of_stable (ρ : Representation ℂ W V) (hρ : ρ.IsIrreducible) (S : Submodule ℂ V) (hS : S ≠ ⊥)
    (hst : ∀ σ : W, ∀ v ∈ S, ρ σ v ∈ S) : S = ⊤ := by sorry
