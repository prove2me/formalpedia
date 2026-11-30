-- Prove2me | Theorems.hex_cc.hex_da.Thm_LefebvreVariations_erdos_woods_two_fails
-- name    : LefebvreVariations.erdos_woods_two_fails
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:29:48.466943+00:00
-- url     : https://prove2.me/theorems/ccdabf67-a34b-49f9-a104-144ea07340c3
-- title:
--   Lefebvre's variations, No. 297 — on a theme by Erdős and Woods: the Erdős–Woods property fails for k = 2
-- statement:
--   There exist two distinct positive integers $a\neq b$ such that every prime dividing $a$ divides $b$ and conversely, and every prime dividing $a+1$ divides $b+1$ and conversely:
--   $$
--   \exists\, a\neq b\ge 1:\quad \operatorname{rad}(a)=\operatorname{rad}(b)\ \text{ and }\ \operatorname{rad}(a+1)=\operatorname{rad}(b+1).
--   $$
--   For instance $a=2$, $b=8$ (both have prime set $\{2\}$, and $3$, $9$ have prime set $\{3\}$).
--
--   The Erdős–Woods conjecture asks for a constant $k$ such that a positive integer $a$ is determined by the prime divisors of each of $a, a+1,\dots,a+k-1$. This statement shows that the property cannot hold for $k=2$ (and hence not for $k=1$ either), so the constant in the conjecture must be at least $3$.
--
--   **Formalization Note** The statement is the negation, for $k=2$, of the property in the parent: `∀ i : Fin 2, ∀ p, Nat.Prime p → (p ∣ a + i ↔ p ∣ b + i)` for two natural numbers `a ≠ b` with `1 ≤ a`, `1 ≤ b`. The coercion of `i : Fin 2` to `ℕ` is written explicitly. The statement is existential, so it is witnessed by a single pair.
--
--   **Why this is a variation.** Variation on erdos_woods_conjecture (Open): that statement asks for some k >= 1 such that the prime divisors of a, a+1, ..., a+k-1 determine a. This witness (2 and 8) shows k = 2, hence k = 1, cannot work, so the conjecture's k is at least 3. It is the negation of the parent's property at k = 2, not a formal special case of it; the parent is untouched for k >= 3.
--    Note: the failure at k = 2 is already known in the literature (family 2^h-2, 2^h(2^h-2)); the parent itself is open, and k = 3 is the open case.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   The pair (2,8) is the case h=2 of the known family (2^h-2, 2^h(2^h-2)), for which the successors 2^h-1 and (2^h-1)^2 have the same prime divisors; this is recorded e.g. in the Erdős–Woods literature (see the survey arXiv:1612.05438 'Arithmetic properties of blocks of consecutive integers', and Wikipedia 'Erdős–Woods number', which also mentions 75/1215). Verified here by direct computation: rad(2)=rad(8), rad(3)=rad(9). No result about k >= 3 is claimed.

import Mathlib

namespace LefebvreVariations

/-- The Erdős–Woods property fails for k = 2: two distinct positive integers a, b with the same prime divisors at positions 0 and 1 (e.g. 2 and 8; 3 and 9). So any k in the Erdős–Woods conjecture must be at least 3.
-/
theorem erdos_woods_two_fails :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      (∀ i : Fin 2, ∀ p : ℕ, Nat.Prime p → (p ∣ a + (i : ℕ) ↔ p ∣ b + (i : ℕ))) ∧
      a ≠ b := by
  sorry

end LefebvreVariations
