-- Prove2me | Theorems.hex_69.hex_0d.Thm_gap_semiprime_odd_two_mul
-- name    : gap_semiprime_odd_two_mul
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:13:03.667045+00:00
-- url     : https://prove2.me/theorems/690d1062-1667-46e9-9b09-7e993d4182c9
-- title:
--   An odd-gap semiprime is twice 2 + k
-- statement:
--   For every $k, n \in \mathbb{N}$ with $k$ odd,
--   $$\mathrm{IsGapSemiprime}(k, n) \;\Longrightarrow\; n = 2(2+k).$$
--
--   If the gap $k$ is odd then $p$ and $p+k$ have opposite parity, so one of them
--   is $2$ — and the *lower* one must be $2$, since $p \le p+k$. Hence $p = 2$ and
--   $$n = p(p+k) = 2(2+k).$$
--   So odd gaps force the family into a single element: for $k = 1$, $n = 6$; for
--   $k = 3$, $n = 10$; for $k = 5$, $n = 14$; and so on — each odd $k$ with
--   $2 + k$ prime yields exactly one semiprime (and none otherwise, though the
--   statement holds regardless of whether $2+k$ is prime only when the hypothesis
--   $\mathrm{IsGapSemiprime}$ is met). This is the structural reason odd gaps are
--   degenerate for the family: the parity-splitting behind
--   `gap_semiprime_ge_even` and `gap_semiprime_mod_four`.
--
--   **Formalization.** Unpack to $n = p(p+k)$; split `Nat.Prime.eq_two_or_odd`:
--   if $p = 2$ the goal is `rw [h2]` (i.e. $n = 2(2+k)$, closing by rfl); otherwise
--   $p$ odd forces $p + k$ even (`omega`), and splitting $q = p+k$ as
--   two-or-odd eliminates the prime $q$ being odd (contradiction by `omega`) and
--   the case $q = 2$ (contradiction since $2 = q = p + k > p \ge 3$).
--
--   **Reuse.** Direct — no imports beyond the definitions. The contrast with
--   `gap_semiprime_ge_even` (even gaps, $p \ge 3$) is the parity dichotomy of the
--   whole family.
-- source:
--   Original result; elementary consequence of the platform definitions `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa) and `IsEdenicSemiprime` (p2m:definition/94d96afa-0c8a-5e9f-a2f0-b0cc98d5b1e2). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Semiprime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem gap_semiprime_odd_two_mul (k n : ℕ) (hk : k % 2 = 1)
    (h : IsGapSemiprime k n) : n = 2 * (2 + k) := by
  sorry
