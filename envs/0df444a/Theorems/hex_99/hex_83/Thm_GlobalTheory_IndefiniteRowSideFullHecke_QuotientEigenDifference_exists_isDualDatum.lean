-- Prove2me | Theorems.hex_99.hex_83.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuotientEigenDifference_exists_isDualDatum
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.exists_isDualDatum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:10:05.800959+00:00
-- url     : https://prove2.me/theorems/99836daa-703b-5f02-8801-e6f3a8f8d56f
-- title:
--   Quotient Eigen Difference: exists is Dual Datum
-- statement:
--   The Quotient Eigen Difference construction uses the exists is Dual Datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/QuotientEigenDifference.lean#L377-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/QuotientEigenDifference.lean#L377-L391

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.exists_isDualDatum (a : Bool → w.valuationSubring) (h : a true ≠ a false) :
    IsDualDatum a (resPair a (1 + 1)) (coordFil a fun s => if s then 0 else 1)
        (coordFil a fun s => if s then 1 else 0) ∧
      ∀ s, Module.finrank C (filSpace (coordFil a fun s => if s then 0 else 1) s) = 1 := by sorry
