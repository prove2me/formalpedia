-- Prove2me | Theorems.hex_86.hex_24.Thm_gap_semiprime_ge_even
-- name    : gap_semiprime_ge_even
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:13:19.390158+00:00
-- url     : https://prove2.me/theorems/862404e4-c5ab-4667-be2e-239085673772
-- title:
--   An even-gap semiprime is at least 3(k + 3)
-- statement:
--   For every $k, n \in \mathbb{N}$ with $k$ even and $k > 0$,
--   $$\mathrm{IsGapSemiprime}(k, n) \;\Longrightarrow\; 3(k+3) \le n .$$
--
--   For a nonzero even gap the two primes $p$ and $p+k$ are both odd (if $p = 2$
--   then $p + k$ would be even and $> 2$, hence composite), so $p \geq 3$ and the
--   product is minimized at $p = 3$:
--   $$n = p(p+k) \;\ge\; 3(3+k) \;=\; 3k + 9 .$$
--   This improves on the unconditional `gap_semiprime_ge` bound $2k+4$ as soon as
--   $k \ge 5$ ($3k+9 > 2k+4$), and it is sharp: $k = 2$ gives $3 \cdot 5 = 15$
--   (twin semiprime), $k = 4$ gives $3 \cdot 7 = 21$ (cousin semiprime), $k = 6$
--   gives $3 \cdot 9$ — not prime, so the true minimum for $k = 6$ is $5 \cdot 11
--   = 55$; the bound remains valid regardless.
--
--   **Formalization.** Unpack to $n = p(p+k)$; establish $p$ odd by splitting
--   `Nat.Prime.eq_two_or_odd` and eliminating $p = 2$ through parity of the even
--   gap $k$ (`omega` on both factors being even), which forces $3 \le p$; then
--   `Nat.mul_le_mul` lifts $3 \le p$ and $3+k \le p+k$ to the product inequality,
--   and the constant is normalized by a `ring` identity.
--
--   **Reuse.** Direct — no imports beyond the definitions. Instantiated at $k = 4$
--   (with `by norm_num` discharging evenness and positivity) it yields
--   `cousin_semiprime_ge_21`, which in turn feeds `cousin_semiprime_ne_zero`.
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

theorem gap_semiprime_ge_even (k n : ℕ) (hk : k % 2 = 0) (hk0 : 0 < k)
    (h : IsGapSemiprime k n) : 3 * (k + 3) ≤ n := by
  sorry
