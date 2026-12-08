-- Prove2me | Theorems.hex_ac.hex_3a.Thm_Noba2018_Periodic_discountedPrefixDominance
-- name    : Noba2018.Periodic.discountedPrefixDominance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:37:51.674492+00:00
-- url     : https://prove2.me/theorems/ac3ae552-9145-5646-b4f9-f1bb9d31bf1b
-- title:
--   Discounted dominance from ordered payment prefixes
-- statement:
--   Summation by parts transfers ordered cumulative prefixes to ordered discounted sums when discount weights decrease.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib

open scoped BigOperators ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.discountedPrefixDominance (a b w : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hw : ∀ i, 0 ≤ w i) (hwdec : Antitone w)
    (h : ∀ n : ℕ, ∑ i ∈ Finset.range n, a i ≤ ∑ i ∈ Finset.range n, b i) :
    (∑' i : ℕ, ENNReal.ofReal (w i*a i)) ≤
      ∑' i : ℕ, ENNReal.ofReal (w i*b i) := by sorry
