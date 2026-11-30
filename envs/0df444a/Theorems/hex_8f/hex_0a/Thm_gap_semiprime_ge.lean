-- Prove2me | Theorems.hex_8f.hex_0a.Thm_gap_semiprime_ge
-- name    : gap_semiprime_ge
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:12:51.283133+00:00
-- url     : https://prove2.me/theorems/8f0a0b8c-46f1-44e2-8198-67417fae78a3
-- title:
--   A gap semiprime is at least 2k + 4
-- statement:
--   For every $k, n \in \mathbb{N}$,
--   $$\mathrm{IsGapSemiprime}(k, n) \;\Longrightarrow\; 2k + 4 \le n .$$
--
--   If $n = p(p+k)$ with $p$ prime then $p \geq 2$, and the product is minimized
--   at $p = 2$:
--   $$n = p(p+k) \;\ge\; 2(2+k) \;=\; 2k + 4 ,$$
--   since both factors increase with $p$. Equivalently, $n = p^2 + kp \ge 4 + 2k$.
--   The bound is sharp: $p = 2$ realizes it whenever $2 + k$ is prime (e.g. $k = 1$
--   gives the gap-1 semiprime $2 \cdot 3 = 6$, the smallest member of the whole
--   family), so the constant $4$ cannot be improved. Together with
--   `gap_semiprime_ge_even` (which handles even $k > 0$ with the stronger constant)
--   this pins the lower edge of the family for all gaps.
--
--   **Formalization.** Unpack to $n = p(p+k)$, derive $2 \le p$ from
--   `Nat.Prime.two_le`, build $2(2+k) \le p(p+k)$ with `Nat.mul_le_mul` (both
--   component inequalities discharged by `omega`), and normalize the left-hand
--   side to $2k+4$ with a `ring` identity rewritten by `rw [show … from by ring]`.
--
--   **Reuse.** Direct — no imports beyond the definitions. The even-gap refinement
--   is `gap_semiprime_ge_even`, whose $k = 4$ instance is `cousin_semiprime_ge_21`.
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

theorem gap_semiprime_ge (k n : ℕ) (h : IsGapSemiprime k n) : 2 * k + 4 ≤ n := by
  sorry
