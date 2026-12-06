-- Prove2me | Theorems.hex_74.hex_56.Thm_PvsNP_interval_or_and_safe_band_requires_only_net_width
-- name    : PvsNP.interval_or_and_safe_band_requires_only_net_width
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T21:21:55.346812+00:00
-- url     : https://prove2.me/theorems/7456ba71-7888-5a1c-89e0-064f208e656f
-- title:
--   Interval OR and AND steps in a safe band depend only on net width
-- statement:
--   Represent a row as a union of integer intervals, whose left endpoints move with one signed width and whose right endpoints remain fixed. Suppose every interval is inhabited at the low endpoint of a band and every pair is separated by a zero at the high endpoint. An arbitrary chronological word of one-sided interval OR and AND updates with width levels staying within that band has exactly the effect of the net width change.
-- source:
--   Exact native-clock summaries and bounded algebraic response

import Mathlib

set_option autoImplicit false

theorem PvsNP.interval_or_and_safe_band_requires_only_net_width {m : ℕ} (left right : Fin m → ℤ) (low high : ℤ)
    (nonempty : ∀ i, left i - low ≤ right i)
    (separated : ∀ i j, i < j → right i + 1 < left j - high)
    (steps : List (Bool × ℕ)) (start : ℤ) :
    let row := fun (level : ℤ) => ({x | ∃ i, left i - level ≤ x ∧ x ≤ right i} : Set ℤ)
    let levelStep := fun (level : ℤ) (step : Bool × ℕ) =>
      if step.1 then level + (step.2 : ℤ) else level - (step.2 : ℤ)
    let windowStep : Set ℤ → (Bool × ℕ) → Set ℤ := fun current step =>
      if step.1 then {x | ∃ y ∈ current, x ≤ y ∧ y ≤ x + step.2}
      else {x | ∀ y, x - step.2 ≤ y → y ≤ x → y ∈ current}
    (∀ level ∈ steps.scanl levelStep start, low ≤ level ∧ level ≤ high) →
      steps.foldl windowStep (row start) = row (steps.foldl levelStep start) := by sorry
