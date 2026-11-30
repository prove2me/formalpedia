-- Prove2me | Theorems.hex_65.hex_a5.Thm_GlobalTheory_LocalApprox_main
-- name    : GlobalTheory.LocalApprox.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:16:18.969042+00:00
-- url     : https://prove2.me/theorems/65a59dfa-303b-55c7-83dc-50860cf8677e
-- title:
--   Local Approx: main
-- statement:
--   The Local Approx construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalNormApproxOfLocalPadicNorm.lean#L37-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalNormApproxOfLocalPadicNorm.lean#L37-L118

import Mathlib
import Definitions.hex_42.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoprimeMulIsIntegralOfPadicIntegralStatement
import Definitions.hex_00.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvOneAddPrimeMulPadicStatement
import Definitions.hex_89.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxUnitPadicTensorStatement
import Definitions.hex_64.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalNormApproxOfLocalPadicNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LocalApprox

theorem GlobalTheory.LocalApprox.main : ∀ (E : Type) [CommRing E] [Algebra ℚ E] [FiniteDimensional ℚ E] (τ : E →ₐ[ℚ] E) (ℓ : ℕ) [Fact ℓ.Prime]
    (a : E) (u : ℚ_[ℓ]ˣ) (z : (ℚ_[ℓ] ⊗[ℚ] E)ˣ), IsUnit a →
    (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] a = algebraMap ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℚ] E) (u : ℚ_[ℓ]) *
      ((z : ℚ_[ℓ] ⊗[ℚ] E) * Algebra.TensorProduct.map (AlgHom.id ℚ_[ℓ] ℚ_[ℓ]) τ (z : ℚ_[ℓ] ⊗[ℚ] E)) →
    ∃ (c : ℚ) (b x y : E), c ≠ 0 ∧ IsUnit b ∧ a = x * (algebraMap ℚ E c * (b * τ b)) ∧
      algebraMap ℚ E c * (b * τ b) = y * a ∧ ∃ d : ℕ, ¬ ℓ ∣ d ∧ IsIntegral ℤ ((d : E) * x) ∧ IsIntegral ℤ ((d : E) * y) := by sorry
