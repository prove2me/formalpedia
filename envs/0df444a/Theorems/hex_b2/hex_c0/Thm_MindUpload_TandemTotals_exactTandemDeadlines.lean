-- Prove2me | Theorems.hex_b2.hex_c0.Thm_MindUpload_TandemTotals_exactTandemDeadlines
-- name    : MindUpload.TandemTotals.exactTandemDeadlines
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-09T06:33:11.903234+00:00
-- url     : https://prove2.me/theorems/b2c001e5-8839-5ba6-964e-5bf203c4ae27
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

import Mathlib.Data.Nat.Init

namespace MindUpload.TandemTotals

def Profile (n cap total : ℕ) (f : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧ f n = total ∧
    ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i + cap

def finish (f g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => max (f (i+1)) (finish f g i) + (g (i+1) - g i)

def Meets (n deadline : ℕ) (f g : ℕ → ℕ) : Prop :=
  finish f g n ≤ deadline

end MindUpload.TandemTotals

namespace MindUpload.TandemTotals

theorem exactTandemDeadlines (n capA capB totalA totalB deadline : ℕ)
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
