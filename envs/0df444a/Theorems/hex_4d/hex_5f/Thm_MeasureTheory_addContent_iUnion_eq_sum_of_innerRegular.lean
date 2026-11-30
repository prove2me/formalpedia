-- Prove2me | Theorems.hex_4d.hex_5f.Thm_MeasureTheory_addContent_iUnion_eq_sum_of_innerRegular
-- name    : MeasureTheory.addContent_iUnion_eq_sum_of_innerRegular
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:54:59.908451+00:00
-- url     : https://prove2.me/theorems/4d5f5e6e-2808-4ef7-b039-3418f8a42f8e
-- title:
--   Measure Theory: add Content i Union eq sum of inner Regular
-- statement:
--   The source theorem `MeasureTheory.addContent_iUnion_eq_sum_of_innerRegular` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/MeasureTheory/Measure/AddContent/CompactSystem.lean#L69-L81

import Mathlib.MeasureTheory.Measure.AddContent
import Mathlib.Topology.Compactness.CompactSystem

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Peter Pfaffelhuber
-/

/-!
# σ-additivity of inner regular contents

An additive content on a ring of sets which is inner regular with respect to a compact system
contained in the ring is σ-additive.

## Main statements

* `tendsto_zero_of_innerRegular_addContent`: such a content is continuous at `∅`.
* `addContent_iUnion_eq_sum_of_innerRegular`: such a content is σ-additive, if it takes finite
  values.
-/

public section

open Filter Set

open scoped ENNReal Topology

open MeasureTheory

variable {α : Type*} {C R : Set (Set α)} {s : ℕ → Set α}

theorem MeasureTheory.addContent_iUnion_eq_sum_of_innerRegular (hR : IsSetRing R) (m : AddContent ℝ≥0∞ R)
    (hm_ne_top : ∀ s ∈ R, m s ≠ ∞)
    (hC : IsCompactSystem C) (hCR : C ⊆ R)
    (h_reg : ∀ A ∈ R, ∀ ε, 0 < ε → ∃ K ∈ C, K ⊆ A ∧ m (A \ K) ≤ ε)
    ⦃f : ℕ → Set α⦄ (hf : ∀ i, f i ∈ R) (hUf : (⋃ i, f i) ∈ R)
    (h_disj : Pairwise (Function.onFun Disjoint f)) :
    m (⋃ i, f i) = ∑' i, m (f i) := by sorry
