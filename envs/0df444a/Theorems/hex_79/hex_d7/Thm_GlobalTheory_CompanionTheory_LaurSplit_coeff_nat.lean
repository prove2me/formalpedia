-- Prove2me | Theorems.hex_79.hex_d7.Thm_GlobalTheory_CompanionTheory_LaurSplit_coeff_nat
-- name    : GlobalTheory.CompanionTheory.LaurSplit.coeff_nat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:24:32.500138+00:00
-- url     : https://prove2.me/theorems/79d7fc85-79f5-5409-a3e2-9f0ee3f46af1
-- title:
--   Laur Split: coeff nat
-- statement:
--   The Laur Split construction uses the coeff nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqCOfToLaurentEqInvert.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqCOfToLaurentEqInvert.lean#L11-L14

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_54.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqCOfToLaurentEqInvert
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LaurSplit
variable {K : Type} [CommRing K]

theorem GlobalTheory.CompanionTheory.LaurSplit.coeff_nat (p : Polynomial K) (k : ℕ) :
    (Polynomial.toLaurent p).coeff (k : ℤ) = p.coeff k := by sorry
