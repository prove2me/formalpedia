-- Prove2me | Theorems.hex_7b.hex_6f.Thm_MeasureTheory_exists_alternating_of_le_upcrossingsBefore_BM8fd8dc52
-- name    : MeasureTheory.exists_alternating_of_le_upcrossingsBefore_BM8fd8dc52
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:59:03.133274+00:00
-- url     : https://prove2.me/theorems/7b6f25ea-7dd3-4244-a824-0c7c574022ed
-- title:
--   Measure Theory: exists alternating of le upcrossings Before
-- statement:
--   The source theorem `MeasureTheory.exists_alternating_of_le_upcrossingsBefore` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Upcrossing.lean#L169-L232

import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/


open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}

theorem MeasureTheory.exists_alternating_of_le_upcrossingsBefore_BM8fd8dc52 (hab : a < b) {m : ℕ}
    (hm : m ≤ upcrossingsBefore a b f N ω) :
    ∃ c : ℕ → ℕ, (∀ i, i + 1 < 2 * m → c i < c (i + 1)) ∧ (∀ i < 2 * m, c i < N)
      ∧ (∀ i < m, f (c (2 * i)) ω ≤ a) ∧ (∀ i < m, b ≤ f (c (2 * i + 1)) ω) := by sorry
