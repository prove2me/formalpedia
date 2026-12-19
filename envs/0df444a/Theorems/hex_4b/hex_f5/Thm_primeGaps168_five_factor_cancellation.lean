-- Prove2me | Theorems.hex_4b.hex_f5.Thm_primeGaps168_five_factor_cancellation
-- name    : primeGaps168_five_factor_cancellation
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:00:12.851811+00:00
-- url     : https://prove2.me/theorems/4bf5585b-5551-507d-9c6f-11c1fac08255
-- title:
--   Five-factor cancellation and ordered triples for rows 6 to 9 of PrimeGaps168
-- statement:
--   Let $S$ have five elements and take real numbers $s_i$ for $i\in S$, and $b,c$. Sum $(-1)^{|D|}(1-\sum_{i\in D}s_i)$ over all subsets of size at most two and add $b$ for each three-element subset. Add $c/6$ for each ordered partition of $S$ into three nonempty blocks of size at most two. Show that the total equals
--   $$6-3\sum_{i\in S}s_i+10b+15c.$$
-- source:
--   Derived for Xinrui Li, PrimeGaps168, https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/certificates/cells.tsv (k=6 through 9, j=3, N=5). See also https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/src/Target168GateAuditLabelsPnt.lean#L19-L48.

import Mathlib
open Finset
set_option maxHeartbeats 3000000

theorem primeGaps168_five_factor_cancellation (s : Fin 5 → ℝ) (b c : ℝ) :
    (∑ D ∈ (univ : Finset (Fin 5)).powerset,
      if D.card ≤ 2 then (-1:ℝ)^D.card * (1 - ∑ i ∈ D, s i)
      else if D.card = 3 then b else 0) +
    (∑ U ∈ (univ : Finset (Fin 5)).powerset, ∑ V ∈ (univ \ U).powerset,
      if (0 < U.card ∧ U.card ≤ 2) ∧ (0 < V.card ∧ V.card ≤ 2) ∧
        (0 < ((univ \ U) \ V).card ∧ ((univ \ U) \ V).card ≤ 2)
      then c/6 else 0) =
    6 - 3 * ∑ i, s i + 10*b + 15*c := by sorry
