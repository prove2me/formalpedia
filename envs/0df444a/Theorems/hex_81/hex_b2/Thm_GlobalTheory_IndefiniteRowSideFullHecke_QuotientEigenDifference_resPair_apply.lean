-- Prove2me | Theorems.hex_81.hex_b2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuotientEigenDifference_resPair_apply
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.resPair_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:19:29.564711+00:00
-- url     : https://prove2.me/theorems/81b2950b-a130-48b4-b9a0-205aea5a4550
-- title:
--   Quotient Eigen Difference: res Pair apply
-- statement:
--   The Quotient Eigen Difference construction uses the res Pair apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/QuotientEigenDifference.lean#L245-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/QuotientEigenDifference.lean#L245-L247

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference
noncomputable section
variable {C : Type} [Field C] {w : Valuation C ℝ≥0}

theorem GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.resPair_apply (a : Bool → w.valuationSubring) (r : ℕ) (x y : Bool → Fin r → C) :
    resPair a r x y =
      ∑ i, (x true i * y true i - x false i * y false i) / ((a true : C) - a false) := by sorry
