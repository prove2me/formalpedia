-- Prove2me | Theorems.hex_ac.hex_c9.Thm_MindUpload_LeaveOutPool_exactThreeLeaveOutPoolingAudit
-- name    : MindUpload.LeaveOutPool.exactThreeLeaveOutPoolingAudit
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T12:54:11.156113+00:00
-- url     : https://prove2.me/theorems/acc98c0c-d608-584b-a9a7-d647fd611b26
-- title:
--   Exact fixed-weight pooled estimate audit from three leave-one-out intervals
-- statement:
--   A fixed-weight synthesis of three studies uses known weights $w_i>0$ and unknown real effects $e_i$. When study $i$ is removed, the two surviving weights are unchanged before renormalization. The reported leave-one-out mean is only known to lie in a nonempty closed interval for each omission. Let $[l_i,u_i]$ be that interval multiplied by the sum of the two surviving weights. Let $S$ be a proposed full weighted sum, i.e. the proposed full mean multiplied by the sum of all three weights.
--
--   Prove that the three omission intervals and the proposed full sum admit one common set of study effects exactly when
--   $$
--   l_1+l_2+l_3\le 2S\le u_1+u_2+u_3.
--   $$
--   The formal statement uses the signed weighted contributions $x,y,z$ directly. Because the weights are positive and the effects are unrestricted real numbers, every feasible set of contributions corresponds to some real effects. The result checks joint numerical consistency, including point intervals. It does not apply when weights are re-estimated after omission, effects are restricted to an additional range, or the intervals have open endpoints.
-- source:
--   https://mind-upload.com/projects/openri/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace MindUpload.LeaveOutPool

theorem exactThreeLeaveOutPoolingAudit
    (S l₁ u₁ l₂ u₂ l₃ u₃ : ℝ)
    (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂) (h₃ : l₃ ≤ u₃) :
    (∃ x y z : ℝ, x+y+z=S ∧
      l₁ ≤ y+z ∧ y+z ≤ u₁ ∧ l₂ ≤ x+z ∧ x+z ≤ u₂ ∧
      l₃ ≤ x+y ∧ x+y ≤ u₃) ↔
    l₁+l₂+l₃ ≤ 2*S ∧ 2*S ≤ u₁+u₂+u₃ := by sorry

end MindUpload.LeaveOutPool
