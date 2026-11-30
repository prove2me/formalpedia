-- Prove2me | Theorems.hex_d6.hex_63.Thm_MeasureTheory_le_upcrossingsBefore_of_alternating_BM8fd8dc52
-- name    : MeasureTheory.le_upcrossingsBefore_of_alternating_BM8fd8dc52
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:03:05.909961+00:00
-- url     : https://prove2.me/theorems/d663b3fc-1858-48ef-8fde-fd6e9c0a7059
-- title:
--   Measure Theory: le upcrossings Before of alternating
-- statement:
--   The source theorem `MeasureTheory.le_upcrossingsBefore_of_alternating` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Upcrossing.lean#L144-L167

import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/


open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}

theorem MeasureTheory.le_upcrossingsBefore_of_alternating_BM8fd8dc52 (hab : a < b) {m : ℕ} {c : ℕ → ℕ}
    (hmono : ∀ i, i + 1 < 2 * m → c i < c (i + 1)) (hN : ∀ i < 2 * m, c i < N)
    (ha : ∀ i < m, f (c (2 * i)) ω ≤ a) (hb : ∀ i < m, b ≤ f (c (2 * i + 1)) ω) :
    m ≤ upcrossingsBefore a b f N ω := by sorry
