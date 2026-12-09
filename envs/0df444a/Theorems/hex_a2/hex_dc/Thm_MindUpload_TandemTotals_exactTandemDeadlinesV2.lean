-- Prove2me | Theorems.hex_a2.hex_dc.Thm_MindUpload_TandemTotals_exactTandemDeadlinesV2
-- name    : MindUpload.TandemTotals.exactTandemDeadlinesV2
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-09T07:26:31.408888+00:00
-- url     : https://prove2.me/theorems/a2dca3ca-aa5b-5239-a910-51df7a369062
-- title:
--   Sharp two-stage imaging pipeline deadlines from aggregate stage timings
-- statement:
--   Consider a fixed sequence of $n$ image tiles. Stage A processes them in order; stage B processes them in the same order, starting each tile only when stage A has finished that tile and stage B has finished the previous tile. Each stage has one processor, starts with no work outstanding, and never waits when it can start its next tile. Jobs may queue freely between stages. All durations are nonnegative integers. For stage A, each duration is at most $a$ and their total is $A$. For stage B the corresponding parameters are $b$ and $B$. Assume $A\le na$ and $B\le nb$. The actual per-tile durations are unknown and the stages have no shared constraints on how their durations may vary.
--
--   For a proposed deadline $D$, prove both claims. First, **some** compatible pair of duration traces finishes by $D$ if and only if
--   $$\max(0,A-(n-i-1)a)+\max(0,B-ib)\le D\qquad (0\le i<n).$$
--   Second, **every** compatible pair finishes by $D$ if and only if
--   $$\min(A,(i+1)a)+\min(B,(n-i)b)\le D\qquad (0\le i<n).$$
--
--   For example, with three tiles, $a=b=4$ and $A=B=6$, the best-case completion time is $6$ and the worst-case completion time is $12$. The two exact tests quantify which deadline claims can be made when coarse timing logs survive but per-tile measurements are unavailable. The public research route motivates measuring pipeline throughput; these bounds concern an idealized ordering with unlimited intermediate buffering, not a claim about actual imaging performance, overlapping shared resources, or specimen validity.
-- source:
--   https://mind-upload.com/future.html

import Definitions.hex_b6.hex_97.Def_MindUpload_TandemTotals_ProfileFinish
import Mathlib.Data.Nat.Init

namespace MindUpload.TandemTotals

theorem exactTandemDeadlinesV2 (n capA capB totalA totalB deadline : ℕ)
    (hA : totalA ≤ n*capA) (hB : totalB ≤ n*capB) :
    ((∃ f g : ℕ → ℕ, Profile n capA totalA f ∧ Profile n capB totalB g ∧
        Meets n deadline f g) ↔
      ∀ i, i < n →
        (totalA - (n-(i+1))*capA) + (totalB - min totalB (i*capB)) ≤ deadline) ∧
    ((∀ f g : ℕ → ℕ, Profile n capA totalA f → Profile n capB totalB g →
        Meets n deadline f g) ↔
      ∀ i, i < n →
        min totalA ((i+1)*capA) + (totalB - (totalB - (n-i)*capB)) ≤ deadline) := by sorry

end MindUpload.TandemTotals
