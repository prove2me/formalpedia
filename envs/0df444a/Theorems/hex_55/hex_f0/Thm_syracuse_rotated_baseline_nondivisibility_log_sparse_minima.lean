-- Prove2me | Theorems.hex_55.hex_f0.Thm_syracuse_rotated_baseline_nondivisibility_log_sparse_minima
-- name    : syracuse_rotated_baseline_nondivisibility_log_sparse_minima
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:07:40.827042+00:00
-- url     : https://prove2.me/theorems/55f0c584-65cc-5444-9f7e-3b5f7cdfb9a1
-- title:
--   Rotated-baseline nondivisibility for long words with logarithmically few entries $\ge 2$
-- statement:
--   Keep every hypothesis of the [rotated-baseline leaf](https://prove2.me/theorems/9f28e7b8-804f-4efd-83e3-1e68362b2b34) on a word $w$ of positive Syracuse valuations, of length $p=|w|\ge 6291$ and sum $H=\sum w$, with $3^p<2^H$: primitivity, the two mean bounds, the baseline budget, and the rotated baseline $2310000\,(2^H-3^p)\le c(w^{(d)})$ for every rotation $w^{(d)}$, where $c$ is the Syracuse affine constant. Assume in addition that $p\ge 2^{56}$ and $2^h\le p$, where $h$ is the number of entries of $w$ that are at least $2$ (so $h\le\log_2 p$). Prove that $2^H-3^p$ does not divide $c(w)$.
--
--   In cycle language: no odd Syracuse cycle above the baseline with $p\ge 2^{56}$ odd steps has a shortcut map with at most $\log_2 p$ local minima.
-- source:
--   Child of Prove2me theorem 5abb04b5-1d7f-5654-8cb4-00913b674765 (Collatz Conjecture mission). Classical in substance: T. Brox, Collatz cycles with few descents, Acta Arith. 92 (2000), 181-188; J. Simons and B. de Weger, Theoretical and computational bounds for m-cycles of the 3n+1 problem, Acta Arith. 117 (2005), 51-70, Lemma 7; here with the explicit Pade input of Prove2me theorem 4e77ff11-7a8f-5bb4-bcab-91d9a1e8d7a4.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_rotated_baseline_nondivisibility_log_sparse_minima (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a) (hlength : 6291 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hlow : 200 * w.sum < 317 * w.length) (hlowSharp : 306 * w.sum < 485 * w.length)
    (hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
      (3 * 2310000 + 1 : ℕ) ^ w.length)
    (hrotatedBaseline : ∀ d : ℕ, d < w.length →
      (2310000 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate d))
    (hregion : 2 ^ 56 ≤ w.length ∧ 2 ^ (w.filter (fun a => 2 ≤ a)).length ≤ w.length) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by sorry
