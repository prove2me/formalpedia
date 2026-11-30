-- Prove2me | Theorems.hex_86.hex_a1.Thm_AndricaConjecture_andrica_record_gap
-- name    : AndricaConjecture.andrica_record_gap
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-11-28T17:51:18.12806+00:00
-- url     : https://prove2.me/theorems/86a1689f-ce25-4136-b560-e0ea540c5647
-- title:
--   Andrica's gap inequality at first-occurrence maximal prime gaps above $B$
-- statement:
--   Let $p_n = \mathrm{Nat.nth}\,\mathrm{Prime}\,n$ be the $n$th prime in Mathlib's zero-based indexing, so that $p_0=2$, $p_1=3$, and so on, and let
--   $$B = 18\,361\,375\,334\,787\,046\,697$$
--   be the prime at which the 80th first-occurrence maximal prime gap begins.
--
--   Call an index $n$ a **first-occurrence record** for the prime gap if every earlier gap is strictly smaller:
--   $$p_{m+1}-p_m < p_{n+1}-p_n \qquad \text{for every } m<n.$$
--   This theorem asserts the gap form of Andrica's conjecture at every record index above $B$:
--   $$p_{n+1}-p_n < 2\sqrt{p_n}+1.$$
--
--   This is the restriction of `AndricaConjecture.andrica_asymptotic_gap` to first-occurrence maximal gaps. Every prime gap is at most the most recent record gap, and the square-root function is increasing, so this record form implies the unrestricted asymptotic gap form. It is the natural sub-target for the maximal-gap approach: it isolates the only gaps that can possibly be large enough to violate Andrica's inequality.
-- source:
--   Restriction of Andrica's conjecture (D. Andrica, Note on a conjecture in prime number theory, Studia Univ. Babeș-Bolyai Math. 31 (1986), no. 4, 44-48, https://zbmath.org/0623.10030) to first-occurrence maximal prime gaps, in the form used by M. Visser, Variants on Andrica's conjecture with and without the Riemann hypothesis, Mathematics 6 (2018), no. 12, 289, section 6, https://arxiv.org/abs/1804.02500. The threshold B is the start of the 80th first-occurrence maximal gap; see OEIS A002386 and A005250.

import Mathlib

namespace AndricaConjecture

theorem andrica_record_gap (n : Nat)
    (hn : 18361375334787046697 < Nat.nth Nat.Prime n)
    (hrec : ∀ m : Nat, m < n →
      Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m <
        Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n) :
    (Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : Real) <
      2 * Real.sqrt (Nat.nth Nat.Prime n : Real) + 1 := by
  sorry

end AndricaConjecture
