-- Prove2me | Theorems.hex_9e.hex_46.Thm_UpperTheory_measurable_of_separating_functionals
-- name    : UpperTheory.measurable_of_separating_functionals
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:44:58.193141+00:00
-- url     : https://prove2.me/theorems/9e463146-3c54-5c3f-950f-c35304086e55
-- title:
--   Upper Theory: measurable of separating functionals
-- statement:
--   The Upper Theory construction uses the measurable of separating functionals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/MeasurableOfSeparatingFunctionals.lean#L4-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/MeasurableOfSeparatingFunctionals.lean#L4-L6

import Mathlib
import Definitions.hex_c9.hex_5c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MeasurableOfSeparatingFunctionals
import Definitions.hex_2d.hex_cf.Def_Development_AutomorphicArithmetic_AdelicQuotients_MeasurableOfSeparatingFunctionals
import Theorems.hex_f1.hex_4d.Thm_UpperTheory_Reformulated_B_Qk65_measurable_of_separating_functionals

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.measurable_of_separating_functionals :
    ∀ {G V ι : Type} [MeasurableSpace G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (l : ι → V →ₗ[ℂ] ℂ), (∀ a, (∀ y, l y a = 0) → a = 0) → ∀ T : G → V, (∀ y, Measurable fun g => l y (T g)) → ∀ L : V →ₗ[ℂ] ℂ, Measurable fun g => L (T g) := by sorry
