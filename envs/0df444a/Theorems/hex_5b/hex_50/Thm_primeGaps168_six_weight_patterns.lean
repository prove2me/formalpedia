-- Prove2me | Theorems.hex_5b.hex_50.Thm_primeGaps168_six_weight_patterns
-- name    : primeGaps168_six_weight_patterns
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:50:04.280784+00:00
-- url     : https://prove2.me/theorems/5b506c20-e578-5081-9c9b-345ae07349a7
-- title:
--   Cancellation in the three exceptional six-factor patterns of PrimeGaps168
-- statement:
--   Index six real numbers $s_i$ from zero and write $S=\sum_i s_i$. Give each index a positive integer weight from one of the vectors below. For each subset $D$ of weight at most four, contribute $(-1)^{|D|}(1-\sum_{i\in D}s_i)$. A subset of weight five containing a weight-one index contributes the entry at position $|D|$ of $(0,0,145,-367,548,-1415,0)/1000$, indexed from zero. All other contributions vanish. Prove that the sum over all subsets is
--   1. $-0.69-S+2s_5$ for $(1,1,1,1,1,4)$,
--   2. $-0.01+S+2s_4-4s_5$ for $(1,1,1,1,2,3)$,
--   3. $-1.659-S+4(s_0+s_1+s_2)$ for $(1,1,1,2,2,2)$.
-- source:
--   Derived for Xinrui Li, PrimeGaps168, https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/certificates/cells.tsv (k=17, j=4, N=6). See also https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/src/Target168GateAuditLabelsPnt.lean#L19-L48.

import Mathlib
open Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem primeGaps168_six_weight_patterns (w : Fin 6 → ℕ) (s : Fin 6 → ℝ)
    (hw : w = ![1,1,1,1,1,4] ∨ w = ![1,1,1,1,2,3] ∨ w = ![1,1,1,2,2,2]) :
    (∑ D ∈ (univ : Finset (Fin 6)).powerset,
      if ∑ i ∈ D, w i ≤ 4 then (-1:ℝ)^D.card * (1 - ∑ i ∈ D, s i)
      else if (∑ i ∈ D, w i) = 5 ∧ ∃ i ∈ D, w i = 1 then
        (![0,0,145,-367,548,-1415,0] : Fin 7 → ℝ) (Fin.ofNat 7 D.card) / 1000
      else 0) =
    if w 5 = 4 then -0.69 - ∑ i, s i + 2*s 5
    else if w 5 = 3 then -0.01 + ∑ i, s i + 2*s 4 - 4*s 5
    else -1.659 - ∑ i, s i + 4*(s 0+s 1+s 2) := by sorry
