-- Prove2me | Theorems.hex_72.hex_12.Thm_UpperTheory_injective_on_span_of_integral_free_submodule
-- name    : UpperTheory.injective_on_span_of_integral_free_submodule
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:22:47.202237+00:00
-- url     : https://prove2.me/theorems/721233b0-aaa9-5a39-ba13-04600bed59d6
-- title:
--   Upper Theory: injective on span of integral free submodule
-- statement:
--   The Upper Theory construction uses the injective on span of integral free submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/InjectiveOnSpanOfIntegralFreeSubmodule.lean#L5-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/InjectiveOnSpanOfIntegralFreeSubmodule.lean#L5-L51

import Definitions.hex_7c.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_FnIndep
import Definitions.hex_1e.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InjectiveOnSpanOfIntegralFreeSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Hi

theorem UpperTheory.injective_on_span_of_integral_free_submodule :
    ∀ (O Ω V α : Type) [CommRing O] [IsDomain O] [Field Ω] [Algebra O Ω] [AddCommGroup V] [Module Ω V] [Module O V] [IsScalarTower O Ω V] (m : ℕ) (ψ : V →ₗ[Ω] (α → Fin m → Ω)) (S : Submodule O V), Function.Injective (algebraMap O Ω) → Module.Free O S → (∀ F ∈ S, ∀ g i, ψ F g i ∈ (algebraMap O Ω).range) → (∀ F ∈ S, ψ F = 0 → F = 0) → ∀ F ∈ Submodule.span Ω (S : Set V), ψ F = 0 → F = 0 := by sorry
