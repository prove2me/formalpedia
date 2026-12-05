-- Prove2me | Theorems.hex_7f.hex_36.Thm_syracuse_rotated_baseline_nondivisibility_at_least_21_minima_dense_or_short
-- name    : syracuse_rotated_baseline_nondivisibility_at_least_21_minima_dense_or_short
-- status  : Open
-- author  : @FormallyCorrect
-- created : 2026-12-05T04:39:13.430991+00:00
-- url     : https://prove2.me/theorems/7f367ea3-f244-526a-88f7-a9dfeab86ced
-- title:
--   Rotated-baseline nondivisibility: at least 21 entries $\ge 2$, short or minima-dense words
-- statement:
--   Keep every hypothesis of the [rotated-baseline leaf](https://prove2.me/theorems/9f28e7b8-804f-4efd-83e3-1e68362b2b34) on a word $w$ of positive Syracuse valuations, of length $p=|w|\ge 6291$ and sum $H=\sum w$, with $3^p<2^H$: primitivity, the two mean bounds, the baseline budget, and the rotated baseline $2310000\,(2^H-3^p)\le c(w^{(d)})$ for every rotation $w^{(d)}$, where $c$ is the Syracuse affine constant. Assume in addition that at least $21$ entries of $w$ are at least $2$, and that $p<2^{56}$ or $p<2^h$ with $h$ the number of such entries. Prove that $2^H-3^p$ does not divide $c(w)$.
--
--   This is an open obligation: with the [case of exactly 20](https://prove2.me/theorems/1b0e82ce-1d0b-5d7d-8b2a-e6ccc4447e71) it gives [the case of at least 20, short or minima-dense](https://prove2.me/theorems/5c17c30f-f926-5a04-8072-51e830cbfe48).
-- source:
--   Child of Prove2me theorem 5c17c30f-f926-5a04-8072-51e830cbfe48 (Collatz Conjecture mission).

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_rotated_baseline_nondivisibility_at_least_21_minima_dense_or_short (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a) (hlength : 6291 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hlow : 200 * w.sum < 317 * w.length) (hlowSharp : 306 * w.sum < 485 * w.length)
    (hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
      (3 * 2310000 + 1 : ℕ) ^ w.length)
    (hrotatedBaseline : ∀ d : ℕ, d < w.length →
      (2310000 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate d))
    (hMany : 21 ≤ (w.filter (fun a => 2 ≤ a)).length)
    (hdense : w.length < 2 ^ 56 ∨ w.length < 2 ^ (w.filter (fun a => 2 ≤ a)).length) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by sorry
