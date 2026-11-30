-- Prove2me | Theorems.hex_97.hex_13.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuotientEigenDifference_finrank_filSpace_coordFil
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.finrank_filSpace_coordFil
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:37:21.673296+00:00
-- url     : https://prove2.me/theorems/971317e0-2681-4a39-bd7e-248d08e023ac
-- title:
--   Quotient Eigen Difference: finrank fil Space coord Fil
-- statement:
--   The Quotient Eigen Difference construction uses the finrank fil Space coord Fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/QuotientEigenDifference.lean#L350-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/QuotientEigenDifference.lean#L350-L375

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.finrank_filSpace_coordFil (a : Bool → w.valuationSubring) (h : a true ≠ a false)
    (κ κ' : Bool → Fin 2) (hκ : ∀ s, κ s ≠ κ' s) (s : Bool) :
    Module.finrank C (filSpace (coordFil a κ) s) = 1 := by sorry
