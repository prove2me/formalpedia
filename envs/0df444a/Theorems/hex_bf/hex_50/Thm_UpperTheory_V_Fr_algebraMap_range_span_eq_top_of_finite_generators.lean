-- Prove2me | Theorems.hex_bf.hex_50.Thm_UpperTheory_V_Fr_algebraMap_range_span_eq_top_of_finite_generators
-- name    : UpperTheory.V.Fr.algebraMap_range_span_eq_top_of_finite_generators
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:01:21.566361+00:00
-- url     : https://prove2.me/theorems/bf504f03-218e-5691-894e-7c205127a3ca
-- title:
--   Fr: algebra Map range span eq top of finite generators
-- statement:
--   The Fr construction uses the algebra Map range span eq top of finite generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/AlgebraMapRangeSpanEqTopOfFiniteGenerators.lean#L5-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/AlgebraMapRangeSpanEqTopOfFiniteGenerators.lean#L5-L46

import Definitions.hex_25.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_StrYMap
import Definitions.hex_40.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AlgebraMapRangeSpanEqTopOfFiniteGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.algebraMap_range_span_eq_top_of_finite_generators :
    ∀ {k G M : Type} [Field k] [AddCommGroup M] [Module k M] (Y : Submodule k (G → k)) (C : ℕ) (a : G → M), Module.rank k Y ≤ C → (∀ f : M →ₗ[k] k, (fun g => f (a g)) ∈ Y) → ∃ T : Finset M, T.card ≤ C ∧ ∀ g, a g ∈ Submodule.span k (T : Set M) := by sorry
