-- Prove2me | Theorems.hex_50.hex_5d.Thm_ABC_erdos_woods_two_conditions_gap_radical
-- name    : ABC.erdos_woods_two_conditions_gap_radical
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-13T09:40:05.862912+00:00
-- url     : https://prove2.me/theorems/505db53d-a81c-59fb-b7db-694828dfc0e0
-- title:
--   Erdos-Woods: two conditions force rad(a(a+1)) to divide the gap
-- statement:
--   If a and a + d have the same prime divisors and a + 1 and a + d + 1 have the same prime divisors, then the squarefree kernel of a (a + 1) divides the gap d. Equivalently rad a * rad (a + 1) divides d, hence d >= rad (a (a + 1)). Consequently, for a fixed starting point every admissible gap lies above rad (a (a + 1)).
-- source:
--   P. Erdos and C. Woods; P. Langevin (1993); radical bookkeeping on the run a, a+1.

import Mathlib

set_option autoImplicit false

namespace ABC

/-- **Two conditions force the gap to be a multiple of `rad (a (a+1))`.**

If `a + i` and `a + d + i` have the same prime divisors for `i = 0` and `i = 1`, then every prime
of `a` and every prime of `a + 1` divides `d`. Since `a` and `a + 1` are coprime, the squarefree
kernel of `a (a + 1)` divides `d`, i.e. `rad (a (a+1)) = rad a * rad (a+1) ∣ d`, hence
`d ≥ rad (a (a+1))`.

Together with the abc upper bound `d < K * rad (a (a+1))^{3/2}` of
`ABC.erdos_woods_fixed_a_finite` this pins every admissible gap for a fixed `a` into the explicit
window `rad (a (a+1)) ≤ d < K * rad (a (a+1))^{3/2}` — an interval whose endpoints both grow with
`a`, which is precisely why no uniform bound in `a` comes out. -/
theorem erdos_woods_two_conditions_gap_radical (a d : ℕ) (hd : 1 ≤ d)
    (h : ∀ i : Fin 2, ∀ p : ℕ, Nat.Prime p → (p ∣ a + (i : ℕ) ↔ p ∣ a + d + (i : ℕ))) :
    (∏ p ∈ (a * (a + 1)).primeFactors, p) ∣ d := by
  sorry

end ABC
