-- Prove2me | Theorems.hex_c3.hex_ed.Thm_primeGaps168_five_exceptional_patterns
-- name    : primeGaps168_five_exceptional_patterns
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:16:58.122851+00:00
-- url     : https://prove2.me/theorems/c3eda482-1e7b-51f8-aa30-c5ff0aca3231
-- title:
--   Cancellation in the two exceptional five-factor patterns of row 11
-- statement:
--   Let $s_0,\ldots,s_4$ be real numbers with sum $S$. Give the indices weights $w=(1,1,1,2,2)$ or $(1,1,1,1,3)$. Each subset $D$ of weight at most three contributes $(-1)^{|D|}(1-\sum_{i\in D}s_i)$. A subset of weight four containing an index of weight one contributes $-0.055$ if it is a pair and $-3.204$ if it is a triple. All other terms vanish. Show that the sum over all subsets is $-15.224-2S$ in the first case and $-2.22+S$ in the second.
-- source:
--   Derived for Xinrui Li, PrimeGaps168, https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/certificates/cells.tsv (k=11, j=3, N=5). See also https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/src/Target168GateAuditLabelsPnt.lean#L19-L48.

import Mathlib
open Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem primeGaps168_five_exceptional_patterns (w : Fin 5 → ℕ) (s : Fin 5 → ℝ)
    (hw : w = ![1,1,1,2,2] ∨ w = ![1,1,1,1,3]) :
    (∑ D ∈ (univ : Finset (Fin 5)).powerset,
      if ∑ i ∈ D, w i ≤ 3 then (-1:ℝ)^D.card * (1 - ∑ i ∈ D, s i)
      else if (∑ i ∈ D, w i) = 4 ∧ ∃ i ∈ D, w i = 1 then
        (![0,0,-55,-3204,0,0] : Fin 6 → ℝ) (Fin.ofNat 6 D.card) / 1000
      else 0) =
    (if w 4 = 2 then -15.224 - 2*∑ i, s i else -2.22 + ∑ i, s i) := by sorry
