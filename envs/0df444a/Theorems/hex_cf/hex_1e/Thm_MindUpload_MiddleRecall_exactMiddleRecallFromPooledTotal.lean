-- Prove2me | Theorems.hex_cf.hex_1e.Thm_MindUpload_MiddleRecall_exactMiddleRecallFromPooledTotal
-- name    : MindUpload.MiddleRecall.exactMiddleRecallFromPooledTotal
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T10:36:52.168635+00:00
-- url     : https://prove2.me/theorems/cf1e491f-16fd-5298-8314-db3bb9e43202
-- title:
--   Exact middle-delay recall counts from three bounded reports and an exact total
-- statement:
--   A synthetic ENGRAM notebook exercise reports counts of recalled items at three ordered delays. Assume the same count scale at all delays and a no-rebound model $a\ge b\ge c$, where $a,b,c$ are the early, middle, and late recall counts. The three individual reports give inclusive integer intervals $[l_i,u_i]$; the exact sum $K=a+b+c$ survives even when none of the three counts does. The early and late intervals are nonempty. Prove that the possible middle counts are exactly the integers in the inclusive interval whose lower and upper endpoints are
--   $$
--   B_- = \max\left(l_2,l_3,K-u_1-u_3,\left\lceil\frac{K-u_1}{2}\right\rceil\right),\qquad
--   B_+ = \min\left(u_2,u_1,K-l_1-l_3,\left\lfloor\frac{K-l_3}{2}\right\rfloor\right).
--   $$
--   Every integer between the endpoints must admit an early and late completion. An empty interval means the summaries are incompatible with the assumed order. For counts in an exercise, the original intervals are already intersected with the allowed count scale. This is a synthetic consistency check under an assumed monotone model, not evidence that human recall cannot rebound, and it does not identify who remembered any item.
-- source:
--   https://mind-upload.com/projects/engram/

import Mathlib.Tactic.Ring

namespace MindUpload.MiddleRecall

theorem exactMiddleRecallFromPooledTotal
    (l₁ u₁ l₂ u₂ l₃ u₃ K b : ℤ)
    (_h₁ : l₁ ≤ u₁) (_h₃ : l₃ ≤ u₃) :
    (∃ a c : ℤ, l₁ ≤ a ∧ a ≤ u₁ ∧ l₂ ≤ b ∧ b ≤ u₂ ∧
      l₃ ≤ c ∧ c ≤ u₃ ∧ c ≤ b ∧ b ≤ a ∧ a+b+c = K) ↔
    max (max l₂ l₃) (max (K-u₁-u₃) ((K-u₁+1)/2)) ≤ b ∧
      b ≤ min (min u₂ u₁) (min (K-l₁-l₃) ((K-l₃)/2)) := by sorry

end MindUpload.MiddleRecall
