-- Prove2me | Theorems.hex_87.hex_09.Thm_UpperTheory_V_AlgebraTools_comap_pow_le
-- name    : UpperTheory.V.AlgebraTools.comap_pow_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:11:33.844444+00:00
-- url     : https://prove2.me/theorems/87091c8b-1972-465d-b08f-2a7a3cd28d85
-- title:
--   Algebra Tools: comap pow le
-- statement:
--   The Algebra Tools construction uses the comap pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ComapPowLe.lean#L5-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ComapPowLe.lean#L5-L18

import Mathlib
import Definitions.hex_48.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ComapPowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct

theorem UpperTheory.V.AlgebraTools.comap_pow_le :
    ∀ {A M M' : Type} [CommRing A] [IsNoetherianRing A] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M'] [Module.Finite A M'] (I : Ideal A) (f : M →ₗ[A] M'), ∃ c : ℕ, ∀ m : ℕ, (I ^ (m + c) • (⊤ : Submodule A M')).comap f ≤ LinearMap.ker f ⊔ I ^ m • (⊤ : Submodule A M) := by sorry
