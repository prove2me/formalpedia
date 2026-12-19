-- Prove2me | Theorems.hex_56.hex_fa.Thm_primeGaps168_seven_factor_cancellation
-- name    : primeGaps168_seven_factor_cancellation
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:04:28.387244+00:00
-- url     : https://prove2.me/theorems/56fab9d3-dfa1-52b2-b285-98c53d450ebc
-- title:
--   Cancellation for seven sieve factors in rows 16 and 17 of PrimeGaps168
-- statement:
--   For $S=\{0,1,\ldots,6\}$ let $s_i$ and $c$ be real. Assign each subset $D$ of size at most three the weight $(-1)^{|D|}(1-\sum_{i\in D}s_i)$. Assign weight $c$ to every four-element subset and zero to all larger subsets. Prove that the total weight is
--   $$-20+10\sum_{i\in S}s_i+35c.$$
--   In rows 16 and 17 this gives the seven-factor weight whenever all triples are small. The exceptional regions require separate corrections.
-- source:
--   Derived for Xinrui Li, PrimeGaps168, https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/certificates/cells.tsv (k=16 and 17, j=5, N=7). See also https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/src/Target168GateAuditLabelsPnt.lean#L19-L48.

import Mathlib
open Finset

theorem primeGaps168_seven_factor_cancellation (s : Fin 7 → ℝ) (c : ℝ) :
    (∑ D ∈ (univ : Finset (Fin 7)).powerset,
      if D.card ≤ 3 then (-1:ℝ)^D.card * (1 - ∑ i ∈ D, s i)
      else if D.card = 4 then c else 0) =
    -20 + 10 * ∑ i, s i + 35*c := by sorry
