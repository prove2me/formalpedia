-- Prove2me | Theorems.hex_57.hex_88.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuotientEigenDifference_mem_freeLattice_bool
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.mem_freeLattice_bool
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:20:45.647799+00:00
-- url     : https://prove2.me/theorems/57883f62-a610-4c8a-9ccf-d536e41d418f
-- title:
--   Quotient Eigen Difference: mem free Lattice bool
-- statement:
--   The Quotient Eigen Difference construction uses the mem free Lattice bool property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/QuotientEigenDifference.lean#L206-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/QuotientEigenDifference.lean#L206-L226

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.mem_freeLattice_bool (a : Bool → w.valuationSubring) (h : a true ≠ a false) {r : ℕ}
    (x : Bool → Fin r → C) :
    x ∈ freeLattice a r ↔ ∀ i, x false i ∈ w.valuationSubring ∧
      (x true i - x false i) / ((a true : C) - a false) ∈ w.valuationSubring := by sorry
