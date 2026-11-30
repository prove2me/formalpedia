-- Prove2me | Theorems.hex_52.hex_89.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuotientEigenDifference_coordFil_ann
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.coordFil_ann
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:37:15.175205+00:00
-- url     : https://prove2.me/theorems/52898e6f-ec20-4a18-a69e-27bae4bee244
-- title:
--   Quotient Eigen Difference: coord Fil ann
-- statement:
--   The Quotient Eigen Difference construction uses the coord Fil ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/QuotientEigenDifference.lean#L326-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/QuotientEigenDifference.lean#L326-L348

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.coordFil_ann (a : Bool → w.valuationSubring) (h : a true ≠ a false)
    (κ κ' : Bool → Fin 2) (hκ : ∀ s, κ s ≠ κ' s) (x : Bool → Fin 2 → C)
    (hx : x ∈ freeLattice a 2) :
    x ∈ coordFil a κ ↔ ∀ y ∈ coordFil a κ', resPair a 2 x y = 0 := by sorry
