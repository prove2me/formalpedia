-- Prove2me | Theorems.hex_aa.hex_6c.Thm_GlobalTheory_CompanionTheory_Completion_mem_pow_smul_top_iff
-- name    : GlobalTheory.CompanionTheory.Completion.mem_pow_smul_top_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:59:47.792962+00:00
-- url     : https://prove2.me/theorems/aa6c9149-8b07-529a-add9-8c0f5799899c
-- title:
--   Completion: mem pow smul top iff
-- statement:
--   The Completion construction uses the mem pow smul top iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemPowSmulTopIff.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemPowSmulTopIff.lean#L10-L12

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_1e.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HenselPolynomialRefinementStatement
import Definitions.hex_b9.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemPowSmulTopIff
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Completion

theorem GlobalTheory.CompanionTheory.Completion.mem_pow_smul_top_iff {T : Type} [CommRing T] (t y : T) (n : ℕ) :
    y ∈ ((Ideal.span {t}) ^ n • ⊤ : Submodule T T) ↔ y ∈ Ideal.span {t ^ n} := by sorry
