-- Prove2me | Theorems.hex_49.hex_b5.Thm_GlobalTheory_CompanionTheory_ValThree_val_three
-- name    : GlobalTheory.CompanionTheory.ValThree.val_three
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:31:16.480274+00:00
-- url     : https://prove2.me/theorems/49b58dca-7c5e-5928-bbae-3cbada95f39a
-- title:
--   Val Three: val three
-- statement:
--   The Val Three construction uses the val three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValThree.lean#L9-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValThree.lean#L9-L37

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_bf.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValThree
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ValThree

theorem GlobalTheory.CompanionTheory.ValThree.val_three : ∀ (B : Type) [CommRing B] (π : B), VAL π → ∀ (f g : B) (M : ℕ), ∃ e₁ e₂ e : B, IsIdempotentElem e₁ ∧ IsIdempotentElem e₂ ∧ IsIdempotentElem e ∧ e₁ * f ∈ Ideal.span {π ^ M} ∧ (1 - e₁) * π ^ M ∈ Ideal.span {f} ∧ e₂ * g ∈ Ideal.span {π ^ M} ∧ (1 - e₂) * π ^ M ∈ Ideal.span {g} ∧ (1 - e₁) * (1 - e₂) * e * f ∈ Ideal.span {g} ∧ (1 - e₁) * (1 - e₂) * (1 - e) * g ∈ Ideal.span {f} := by sorry
