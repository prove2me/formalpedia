-- Prove2me | Theorems.hex_5d.hex_d6.Thm_UpperTheory_Reformulated_B_Qh51_riesz_representation_sesquilinear
-- name    : UpperTheory.Reformulated.B.Qh51.riesz_representation_sesquilinear
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:01:33.402518+00:00
-- url     : https://prove2.me/theorems/5dd6ac58-03d1-4e34-9f89-c87ddf917567
-- title:
--   Qh51: riesz representation sesquilinear
-- statement:
--   The Qh51 construction uses the riesz representation sesquilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/RieszRepresentationSesquilinear.lean#L3-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/RieszRepresentationSesquilinear.lean#L3-L27

import Mathlib
import Definitions.hex_7d.hex_d4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RieszRepresentationSesquilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qh51.riesz_representation_sesquilinear :
    ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module ℂ V] [FiniteDimensional ℂ V]
    (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ),
    (∀ (a b : V), ((B : V → V →ₗ⋆[ℂ] ℂ) b : V → ℂ) a = Star.star (((B : V → V →ₗ⋆[ℂ] ℂ) a : V → ℂ) b)) →
      (∀ (a : V), a ≠ (0 : V) → (0 : ℝ) < (((B : V → V →ₗ⋆[ℂ] ℂ) a : V → ℂ) a).re) →
        ∀ (L : V →ₗ⋆[ℂ] ℂ), ∃ (u : V), ∀ (b : V), (L : V → ℂ) b = ((B : V → V →ₗ⋆[ℂ] ℂ) u : V → ℂ) b := by sorry
