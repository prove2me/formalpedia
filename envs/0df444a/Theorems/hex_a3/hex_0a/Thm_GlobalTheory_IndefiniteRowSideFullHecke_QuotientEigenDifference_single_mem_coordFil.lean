-- Prove2me | Theorems.hex_a3.hex_0a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuotientEigenDifference_single_mem_coordFil
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.single_mem_coordFil
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:21:12.115063+00:00
-- url     : https://prove2.me/theorems/a30af9e8-aad7-4b84-a5ec-80914cf307de
-- title:
--   Quotient Eigen Difference: single mem coord Fil
-- statement:
--   The Quotient Eigen Difference construction uses the single mem coord Fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/QuotientEigenDifference.lean#L314-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/QuotientEigenDifference.lean#L314-L324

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.single_mem_coordFil (a : Bool → w.valuationSubring) (h : a true ≠ a false)
    (κ : Bool → Fin 2) (s : Bool) (i : Fin 2) (hi : i ≠ κ s) :
    (Pi.single s (Pi.single i ((a true : C) - a false)) : Bool → Fin 2 → C) ∈ coordFil a κ := by sorry
