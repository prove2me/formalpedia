-- Prove2me | Theorems.hex_79.hex_45.Thm_GlobalTheory_CompanionTheory_Dblock_smul_eq_zero_of_lTensor_subtype_eq_zero
-- name    : GlobalTheory.CompanionTheory.Dblock.smul_eq_zero_of_lTensor_subtype_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:07.255217+00:00
-- url     : https://prove2.me/theorems/79454711-465e-53b0-8ffa-5ad3c13e79aa
-- title:
--   Dblock: smul eq zero of l Tensor subtype eq zero
-- statement:
--   The Dblock construction uses the smul eq zero of l Tensor subtype eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmulEqZeroOfLTensorSubtypeEqZero.lean#L8-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmulEqZeroOfLTensorSubtypeEqZero.lean#L8-L59

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_fa.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfLTensorSubtypeEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Dblock

theorem GlobalTheory.CompanionTheory.Dblock.smul_eq_zero_of_lTensor_subtype_eq_zero :
    ∀ (R : Type) [CommRing R] [IsDomain R] [ValuationRing R] (r : ℕ → R) (N : Type)
      [AddCommGroup N] [Module R N] (K : Type) [AddCommGroup K] [Module R K] (I : Submodule R K),
      (∀ (a : R) (x : K), a ≠ 0 → a • x ∈ I → ∀ k, r k • x ∈ I) →
      ∀ w : N ⊗[R] I, I.subtype.lTensor N w = 0 → ∀ k, r k • w = 0 := by sorry
