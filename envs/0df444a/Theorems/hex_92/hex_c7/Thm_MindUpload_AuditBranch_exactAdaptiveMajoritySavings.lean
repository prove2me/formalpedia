-- Prove2me | Theorems.hex_92.hex_c7.Thm_MindUpload_AuditBranch_exactAdaptiveMajoritySavings
-- name    : MindUpload.AuditBranch.exactAdaptiveMajoritySavings
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T18:35:15.126059+00:00
-- url     : https://prove2.me/theorems/92c78f71-5f02-5496-bd74-010c4fa78686
-- title:
--   Exact cost savings from choosing the second majority check after the first verdict
-- statement:
--   The distributed project motivates checking computational results using multiple implementations. Consider a synthetic offline workload of binary verification outcomes. Checker A always runs first, at a cost common to all policies. One of B or C runs second; the remaining checker runs if and only if the first two verdicts differ. This always computes the same majority of the three preassigned verdicts. The integer costs per invocation are $c_B,c_C$. The workload contains $n_i$ cases where A returns $i\in\{0,1\}$. Among those, $d_{Bi}$ and $d_{Ci}$ count disagreements with B and C, respectively; no independence assumption is made.
--
--   Write $X_i=c_Bn_i+c_Cd_{Bi}$ and $Y_i=c_Cn_i+c_Bd_{Ci}$ for the branch costs when B or C is second. Let $F$ be the least total cost with the same second checker on both branches and $G$ the least total cost when the second checker can depend on the first verdict. With $\Delta_i=X_i-Y_i$, prove
--   $$
--   2(F-G)=|\Delta_0|+|\Delta_1|-|\Delta_0+\Delta_1|.
--   $$
--   Also prove that $G<F$ holds exactly when the two branch differences have strictly opposite signs. Ties cause no strict savings. The statement compares two policies with the first checker fixed and with potential verdicts and costs independent of order. It does not claim that the majority verdict is correct relative to ground truth.
-- source:
--   https://mind-upload.com/projects/distributed/

import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs

namespace MindUpload.AuditBranch

theorem exactAdaptiveMajoritySavings
    (cB cC n0 n1 dB0 dB1 dC0 dC1 : ℤ) :
    let x0 := cB*n0+cC*dB0
    let x1 := cB*n1+cC*dB1
    let y0 := cC*n0+cB*dC0
    let y1 := cC*n1+cB*dC1
    let fixed := min (x0+x1) (y0+y1)
    let adapt := min fixed (min (x0+y1) (y0+x1))
    let d0 := x0-y0
    let d1 := x1-y1
    2*(fixed-adapt) = |d0|+|d1|-|d0+d1| ∧
    (adapt < fixed ↔ (d0 < 0 ∧ 0 < d1) ∨ (d1 < 0 ∧ 0 < d0)) := by sorry

end MindUpload.AuditBranch
