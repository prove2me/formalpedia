-- Prove2me | Theorems.hex_9b.hex_26.Thm_primeGaps168_six_factor_cancellation
-- name    : primeGaps168_six_factor_cancellation
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:37:05.581269+00:00
-- url     : https://prove2.me/theorems/9b2651e5-1de7-575c-a433-a20533e48da1
-- title:
--   Exact cancellation in the six-factor sieve weights of PrimeGaps168
-- statement:
--   Let $S=\{0,1,2,3,4,5\}$ and let $s_i,b,c$ be real numbers. Call a subset small if it has fewer than three elements or is a triple omitting $5$. Give small subsets weight
--   $$w(D)=(-1)^{|D|}\left(1-\sum_{i\in D}s_i\right).$$
--   Give triples containing $5$ weight $b$ and four-element subsets omitting $5$ weight $c$. All remaining subsets have weight zero. Show that
--   $$\sum_{D\subseteq S} w(D)=2\sum_{i\in S}s_i-6s_5+10b+5c.$$
--   This identity evaluates the subset contribution before the three-colour term in the six-factor integrals of rows 12 through 15.
-- source:
--   Derived for Xinrui Li, PrimeGaps168, https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/certificates/cells.tsv (k=12 through 15, j=4, N=6). See also https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/src/Target168GateAuditLabelsPnt.lean#L19-L48.

import Mathlib
open Finset

theorem primeGaps168_six_factor_cancellation (s : Fin 6 → ℝ) (b c : ℝ) :
    (∑ D ∈ (univ : Finset (Fin 6)).powerset,
      if D.card < 3 ∨ D.card = 3 ∧ 5 ∉ D then
        (-1:ℝ)^D.card * (1 - ∑ i ∈ D, s i)
      else if D.card = 3 then b else if D.card = 4 ∧ 5 ∉ D then c else 0) =
    2 * ∑ i, s i - 6 * s 5 + 10*b + 5*c := by sorry
