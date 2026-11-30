-- Prove2me | Theorems.hex_78.hex_77.Thm_UpperTheory_irreducible_projection_exists
-- name    : UpperTheory.irreducible_projection_exists
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:31:34.749142+00:00
-- url     : https://prove2.me/theorems/7877e211-d7ea-545b-90a1-6d5bac9987c9
-- title:
--   Upper Theory: irreducible projection exists
-- statement:
--   The Upper Theory construction uses the irreducible projection exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrreducibleProjectionExists.lean#L22-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrreducibleProjectionExists.lean#L22-L76

import Mathlib
import Definitions.hex_f3.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrreducibleProjectionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.irreducible_projection_exists :
    ∀ {H V M : Type} [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
        (σ : Representation ℂ H V) (ρ : Representation ℂ H M), σ.IsIrreducible →
        ∀ (Y : Submodule ℂ M),
          Y ≤ ⨆ (f : { f : V →ₗ[ℂ] M // (∀ (g : H) (v : V), f (σ g v) = ρ g (f v)) ∧ LinearMap.range f ≤ Y }),
            LinearMap.range f.1 →
          ∀ {F : M}, F ∈ Y → F ≠ 0 →
            ∃ p : M →ₗ[ℂ] V, (∀ (g : H), ∀ y ∈ Y, p (ρ g y) = σ g (p y)) ∧ p F ≠ 0 := by sorry
