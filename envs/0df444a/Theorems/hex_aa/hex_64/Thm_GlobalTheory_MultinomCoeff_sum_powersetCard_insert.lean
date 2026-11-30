-- Prove2me | Theorems.hex_aa.hex_64.Thm_GlobalTheory_MultinomCoeff_sum_powersetCard_insert
-- name    : GlobalTheory.MultinomCoeff.sum_powersetCard_insert
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:08:13.942414+00:00
-- url     : https://prove2.me/theorems/aa64baaf-4e17-5005-a109-a208d10e93e0
-- title:
--   Multinom Coeff: sum powerset Card insert
-- statement:
--   The Multinom Coeff construction uses the sum powerset Card insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSumPowMulFactorial.lean#L33-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSumPowMulFactorial.lean#L33-L63

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_69.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
open GlobalTheory GlobalTheory.MultinomCoeff

theorem GlobalTheory.MultinomCoeff.sum_powersetCard_insert {σ : Type} [DecidableEq σ] (A : Finset σ) (k : ℕ) (f : Finset σ → ℝ) :
    ∑ U ∈ A.powersetCard k, ∑ s ∈ A \ U, f (insert s U)
      = ((k:ℝ) + 1) * ∑ V ∈ A.powersetCard (k+1), f V := by sorry
