-- Prove2me | Theorems.hex_a8.hex_5a.Thm_GlobalTheory_CompanionTheory_LaurSplit_coeff_neg
-- name    : GlobalTheory.CompanionTheory.LaurSplit.coeff_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:24:30.935015+00:00
-- url     : https://prove2.me/theorems/a85a7211-80eb-54eb-80aa-47d9309c3d15
-- title:
--   Laur Split: coeff neg
-- statement:
--   The Laur Split construction uses the coeff neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqCOfToLaurentEqInvert.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqCOfToLaurentEqInvert.lean#L16-L22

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

theorem GlobalTheory.CompanionTheory.LaurSplit.coeff_neg (p : Polynomial K) (k : ℤ) (hk : k < 0) :
    (Polynomial.toLaurent p).coeff k = 0 := by sorry
