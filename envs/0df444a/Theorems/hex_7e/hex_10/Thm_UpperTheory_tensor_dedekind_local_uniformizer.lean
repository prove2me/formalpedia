-- Prove2me | Theorems.hex_7e.hex_10.Thm_UpperTheory_tensor_dedekind_local_uniformizer
-- name    : UpperTheory.tensor_dedekind_local_uniformizer
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:13:06.148287+00:00
-- url     : https://prove2.me/theorems/7e10c42a-19c2-5255-a87a-a7f52527e399
-- title:
--   Upper Theory: tensor dedekind local uniformizer
-- statement:
--   The Upper Theory construction uses the tensor dedekind local uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TensorDedekindLocalUniformizer.lean#L142-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TensorDedekindLocalUniformizer.lean#L142-L291

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_40.hex_47.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SpecializationTensorRingHomProperties
import Definitions.hex_6a.hex_1a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsPsi
import Definitions.hex_f5.hex_e4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TensorDedekindLocalUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.FunctionField UpperTheory.Et.Sel
open scoped TensorProduct

theorem UpperTheory.tensor_dedekind_local_uniformizer :
    ∀ (k L B : Type) [Field k] [IsAlgClosed k] [Field L] [IsAlgClosed L] [Algebra k L] [CommRing B] [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B] [IsDedekindDomain (L ⊗[k] B)], ¬ IsField B → ¬ IsField (L ⊗[k] B) → ∀ m : Ideal (L ⊗[k] B), m.IsMaximal → ∀ a b : L ⊗[k] B, a ≠ 0 → b ≠ 0 → ∃ (π s t s' t' : L ⊗[k] B) (e e' : ℕ), π ≠ 0 ∧ s ∉ m ∧ t ∉ m ∧ s' ∉ m ∧ t' ∉ m ∧ a * s = t * π ^ e ∧ b * s' = t' * π ^ e' ∧ ∃ S : Finset L, ∀ R : Subalgebra k L, (S : Set L) ⊆ R → ∀ (φ : R →ₐ[k] k) (a₀ b₀ : B), Spz R φ a a₀ → Spz R φ b b₀ → ∃ P : IsDedekindDomain.HeightOneSpectrum B, P.intValuation a₀ = WithZero.exp (-(e : ℤ)) ∧ P.intValuation b₀ = WithZero.exp (-(e' : ℤ)) := by sorry
