-- Prove2me | Theorems.hex_8b.hex_6f.Thm_zetaF_zero_free_book
-- name    : zetaF_zero_free_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-10T00:41:33.690208+00:00
-- url     : https://prove2.me/theorems/8b6f2de9-03a2-5172-a37e-cba7e76c3b39
-- statement:
--   Zero-free regions for $\zeta$-side auxiliary function $(s-1)\zeta(s)$: it never vanishes on $\Re s > 1$, and never vanishes on the strip $-1 < \Re s < 0$. The second statement uses the functional equation on $\Re s \le 1/4$ together with $\Gamma(1-s)\neq 0$ and $\sin(\pi s/2)\neq 0$ on that strip, reducing to zero-freeness on $\Re s > 1$.

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI

open Complex Metric
open scoped Real
open Helfgott

theorem zetaF_zero_free_book :
    (∀ s : ℂ, 1 < s.re → zetaF s ≠ 0) ∧
    (∀ s : ℂ, -1 < s.re → s.re < 0 → zetaF s ≠ 0) := by
  sorry
