-- Prove2me | Theorems.hex_79.hex_d2.Thm_GlobalTheory_CompanionTheory_SnakeCov_prodLeft_eq_rTensor
-- name    : GlobalTheory.CompanionTheory.SnakeCov.prodLeft_eq_rTensor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:51:34.954041+00:00
-- url     : https://prove2.me/theorems/79d2e423-6794-5141-ac34-09f399119969
-- title:
--   Snake Cov: prod Left eq r Tensor
-- statement:
--   The Snake Cov construction uses the prod Left eq r Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdLeftEqRTensor.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdLeftEqRTensor.lean#L10-L19

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_c2.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulSmulMemRange
import Definitions.hex_82.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdLeftEqRTensor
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SnakeCov

theorem GlobalTheory.CompanionTheory.SnakeCov.prodLeft_eq_rTensor {A B₁ B₂ K : Type} [CommRing A] [AddCommGroup B₁] [Module A B₁]
    [AddCommGroup B₂] [Module A B₂] [AddCommGroup K] [Module A K] (w : (B₁ × B₂) ⊗[A] K) :
    TensorProduct.prodLeft A A B₁ B₂ K w =
      ((LinearMap.fst A B₁ B₂).rTensor K w, (LinearMap.snd A B₁ B₂).rTensor K w) := by sorry
