-- Prove2me | Theorems.hex_d4.hex_81.Thm_GlobalTheory_CompanionTheory_LaurSplit_eq_C_of_toLaurent_eq_invert
-- name    : GlobalTheory.CompanionTheory.LaurSplit.eq_C_of_toLaurent_eq_invert
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:24:44.287354+00:00
-- url     : https://prove2.me/theorems/d48116df-97e7-428e-80c4-04eb50595959
-- title:
--   Laur Split: eq C of to Laurent eq invert
-- statement:
--   The Laur Split construction uses the eq C of to Laurent eq invert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqCOfToLaurentEqInvert.lean#L24-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqCOfToLaurentEqInvert.lean#L24-L45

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

theorem GlobalTheory.CompanionTheory.LaurSplit.eq_C_of_toLaurent_eq_invert (a b : Polynomial K)
    (h : Polynomial.toLaurent a = LaurentPolynomial.invert (Polynomial.toLaurent b)) :
    a = Polynomial.C (a.coeff 0) ∧ b = Polynomial.C (a.coeff 0) := by sorry
