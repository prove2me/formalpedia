-- Prove2me | Theorems.hex_89.hex_43.Thm_syracuse_rotated_baseline_nondivisibility_at_least_19_minima
-- name    : syracuse_rotated_baseline_nondivisibility_at_least_19_minima
-- status  : Open
-- author  : @FormallyCorrect
-- created : 2026-12-04T20:17:41.899597+00:00
-- url     : https://prove2.me/theorems/894333d1-829c-57d2-9932-d9f71c848692
-- title:
--   Rotated-baseline nondivisibility for words with at least 19 entries $\ge 2$
-- statement:
--   Keep every hypothesis of the [rotated-baseline leaf](https://prove2.me/theorems/9f28e7b8-804f-4efd-83e3-1e68362b2b34) on a word $w$ of positive Syracuse valuations, of length $p=|w|\ge 6291$ and sum $H=\sum w$, with $3^p<2^H$: primitivity, the two mean bounds, the baseline budget, and the rotated baseline $2310000\,(2^H-3^p)\le c(w^{(d)})$ for every rotation $w^{(d)}$, where $c$ is the Syracuse affine constant. Assume in addition that at least $19$ entries of $w$ are at least $2$. Prove that $2^H-3^p$ does not divide $c(w)$.
--
--   This is an open obligation: together with the companion statement for at most 18 such entries it gives the [rotated-baseline leaf](https://prove2.me/theorems/9f28e7b8-804f-4efd-83e3-1e68362b2b34). In cycle language it asks to exclude odd Syracuse cycles above the baseline whose shortcut map has at least 19 local minima.
-- source:
--   Complementary child of Prove2me theorem 9f28e7b8-804f-4efd-83e3-1e68362b2b34 (Collatz Conjecture mission).

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_rotated_baseline_nondivisibility_at_least_19_minima (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a) (hlength : 6291 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hlow : 200 * w.sum < 317 * w.length) (hlowSharp : 306 * w.sum < 485 * w.length)
    (hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
      (3 * 2310000 + 1 : ℕ) ^ w.length)
    (hrotatedBaseline : ∀ d : ℕ, d < w.length →
      (2310000 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate d))
    (hMany : 19 ≤ (w.filter (fun a => 2 ≤ a)).length) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by sorry
