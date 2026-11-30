-- Prove2me | Theorems.hex_5f.hex_07.Thm_GlobalTheory_CompanionTheory_Coproduct_coproduct_low_and_coface
-- name    : GlobalTheory.CompanionTheory.Coproduct.coproduct_low_and_coface
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:30:42.25715+00:00
-- url     : https://prove2.me/theorems/5f07d4ac-227a-5c8c-b702-3f9ca4694c68
-- title:
--   Coproduct: coproduct low and coface
-- statement:
--   The Coproduct construction uses the coproduct low and coface property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BijectiveAlgebraMapZero.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BijectiveAlgebraMapZero.lean#L58-L60

import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_9b.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveAlgebraMapZero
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Coproduct

theorem GlobalTheory.CompanionTheory.Coproduct.coproduct_low_and_coface : ∀ (A : Type) [CommRing A](B : Type) [CommRing B] [Algebra A B] (K : ℕ → Type) [∀ n, CommRing (K n)] [∀ n, Algebra A (K n)] (ι : ∀ n, Fin n → (B →ₐ[A] K n)), (∀ n, IsWP (ι n)) → Function.Bijective (algebraMap A (K 0)) ∧ Function.Bijective (ι 1 0) ∧ ∃ δ : ∀ n, Fin (n + 1) → (K n →ₐ[A] K (n + 1)), ∀ n k i, (δ n k).comp (ι n i) = ι (n + 1) (k.succAbove i) := by sorry
