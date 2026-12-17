-- Prove2me | Theorems.hex_bc.hex_38.Thm_Sublemma_MO_mo_513625
-- name    : Sublemma.MO.mo_513625
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:11.971905+00:00
-- url     : https://prove2.me/theorems/bc38636f-3396-50e7-8b73-a6f6921cb7b5
-- title:
--   Cousin primes cannot take these forms
-- statement:
--   # Cousin primes cannot take these forms
--
--   Source: https://mathoverflow.net/questions/513625
--   Credit: Sudharsan Rajendiran
--
--   For positive integers `x, y` consider the four forms
--   `k1 = 12xy - 2x - 2y + 1`, `k2 = 12xy + 2x + 2y + 1`, `k3 = 12xy + 2x - 2y - 1` and
--   `k4 = 12xy - 2x + 2y - 1`. The question asks whether the odd numbers not of any of these forms,
--   multiplied by `3`, are exactly the averages of two cousin primes (primes `p` and `p + 4`), that
--   is, whether for odd `n` the numbers `3n - 2` and `3n + 2` are both prime precisely when `n` is
--   not of the form `k1`, `k2`, `k3` or `k4`.
--
--   We prove this for every odd `n ≥ 3` (for `n = 1` it fails, as `3 · 1 - 2 = 1` is not prime; for
--   even `n` both `3n ∓ 2` are even). The reason is that `3 k1 - 2 = (6x - 1)(6y - 1)`,
--   `3 k2 - 2 = (6x + 1)(6y + 1)`, `3 k3 + 2 = (6x - 1)(6y + 1)` and `3 k4 + 2 = (6x + 1)(6y - 1)`.
--
--   Conventions:
--   - `n` is a natural number; since `n ≥ 3`, the truncated subtraction `3 * n - 2` is the true value.
--   - The four forms are written over `ℤ` with `x, y : ℤ`, `1 ≤ x`, `1 ≤ y`, and compared with the
--     cast `(n : ℤ)`.
-- source:
--   https://mathoverflow.net/questions/513625

import Mathlib
import Definitions.hex_2a.hex_98.Def_Sublemma_Rem_mo_513625

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_513625 : ∀ n : ℕ, Odd n → 3 ≤ n →
    ((3 * n - 2).Prime ∧ (3 * n + 2).Prime ↔ ¬ IsForm n) := by sorry
end Sublemma.MO
