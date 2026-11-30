-- Prove2me | Theorems.hex_ca.hex_ad.Thm_GlobalTheory_FixNormField_fixed_classes_mod_norms
-- name    : GlobalTheory.FixNormField.fixed_classes_mod_norms
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:31:01.747675+00:00
-- url     : https://prove2.me/theorems/caada6dc-6e31-5d9d-a3d5-39b9ae0dd4e1
-- title:
--   Fix Norm Field: fixed classes mod norms
-- statement:
--   The Fix Norm Field construction uses the fixed classes mod norms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteClassesModuloInvolutionNorms.lean#L216-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteClassesModuloInvolutionNorms.lean#L216-L353

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
import Definitions.hex_d2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedEqRepMulNormMulFixedUnit
import Definitions.hex_38.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteFixedUnitsModFixedSquares
import Definitions.hex_7f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteClassesModuloInvolutionNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FixNormCls GlobalTheory.LocalDivisor
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.FixNormField
open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors
open NumberField IsDedekindDomain
open scoped TensorProduct Classical nonZeroDivisors

theorem GlobalTheory.FixNormField.fixed_classes_mod_norms : ∀ (K : Type) [Field K] [NumberField K]
    (τ : K ≃+* K), (∀ x, τ (τ x) = x) → ∀ S : Finset ℕ,
    ∃ M : Finset K, ∀ a : K, a ≠ 0 → τ a = a →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ S → ∃ (b x y : K), b ≠ 0 ∧ a = x * (b * τ b) ∧ b * τ b = y * a ∧
      ∃ d : ℕ, ¬ ℓ ∣ d ∧ IsIntegral ℤ ((d : K) * x) ∧ IsIntegral ℤ ((d : K) * y)) →
    ∃ m ∈ M, ∃ e : K, e ≠ 0 ∧ a = e * m * τ e := by sorry
