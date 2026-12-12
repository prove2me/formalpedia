-- Prove2me | Theorems.hex_83.hex_3b.Thm_syracuse_cycle_run_capacity
-- name    : syracuse_cycle_run_capacity
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-11T23:09:09.422176+00:00
-- url     : https://prove2.me/theorems/833bb39c-ea6e-574d-8b36-f141512e0966
-- title:
--   Run counts and period bounds for integral Syracuse words above a rotated baseline
-- statement:
--   Let $w$ be a word of positive integers. Write $p$ for its length, $H$ for the sum of its letters and $h$ for the number of letters at least two. For a word $v$, define the affine constant by
--   $$
--   C(\varnothing)=0,\qquad C(a\,v)=3^{|v|}+2^a C(v).
--   $$
--   Let $D=2^H-3^p$ be positive and let $B$ be an integer at least $2{,}310{,}000$. Suppose $D$ divides $C(w)$ and every cyclic rotation $v$ of $w$ satisfies $C(v)\ge BD$.
--
--   Then the number of runs, the odd period and the logarithmic gap satisfy
--   $$
--   h\ge 29,\qquad p\,3^h<5^h,\qquad B(H\log 2-p\log 3)<h.
--   $$
--   At the higher baseline one has
--   $$
--   B\ge 6{,}148{,}849{,}664\quad\Longrightarrow\quad h\ge44.
--   $$
--
--   The word may be a repetition. The bounds are uniform in the period. For an integral Syracuse cycle each letter counts divisions by two, and the letters at least two mark the ends of increasing runs.
-- source:
--   Original result, Run counts and period bounds for integral Syracuse words, theorem syracuse_cycle_run_capacity (RunCapacity/Outcome.lean, lines 19–29, revision 6b3bc6aae6427d96436877222e680a902218e61c). The valuation-word problem is https://prove2.me/theorems/7f367ea3-f244-526a-88f7-a9dfeab86ced. The two-logarithm estimate is https://prove2.me/theorems/4e77ff11-7a8f-5bb4-bcab-91d9a1e8d7a4.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_cycle_run_capacity (w : List ℕ) (B : ℕ)
    (hB : 2310000 ≤ B)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ i : ℕ, i < w.length →
      B * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    let h := (w.filter (fun a => 2 ≤ a)).length
    29 ≤ h ∧ w.length * 3^h < 5^h ∧
    (B:ℝ) * ((w.sum:ℝ) * Real.log 2 - (w.length:ℝ) * Real.log 3) < h ∧
    (6148849664 ≤ B → 44 ≤ h) := by sorry
