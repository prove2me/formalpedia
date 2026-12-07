-- Prove2me | Theorems.hex_94.hex_ba.Thm_MindUpload_DeadlineTrace_serialRunDeadlineCertificate
-- name    : MindUpload.DeadlineTrace.serialRunDeadlineCertificate
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-07T08:35:18.370612+00:00
-- url     : https://prove2.me/theorems/94ba98da-6cad-5507-9cfa-5a8973656ece
-- title:
--   An exact missed-deadline certificate for a fixed-order simulation trace
-- statement:
--   The R09 benchmark agenda asks for simulation speed relative to real time, not merely throughput. A trace can match aggregate speed and still miss a feedback deadline. Model one causal, serial run whose next step cannot start until the previous step completes. There are $n$ steps indexed by $i=0,\ldots,n-1$. The simulator is initially available at integer time $S$. Step $i$ has release time $a_i$, deadline $d_i$, and nonnegative measured service time $W_{i+1}-W_i$, where $W_i$ is cumulative work. All clock times use the same integer time unit. Idle time is allowed; work may not overlap or be reordered.
--
--   Prove that the trace admits a schedule meeting every deadline if and only if both families of inequalities hold:
--   $$
--    S+W_{i+1}-W_0\le d_i\quad(0\le i<n),\qquad
--    a_j+W_{i+1}-W_j\le d_i\quad(0\le j\le i<n).
--   $$
--   Thus a missed deadline can be certified by one initial-availability prefix or one overloaded contiguous block with a single release endpoint. The condition cares about measured bursts rather than just the total: with $S=0$, release times $(0,2,4)$, service times $(1,3,2)$ and deadlines $(2,5,6)$, total work is six and each isolated step fits, but steps 1 and 2 cannot both finish by time six.
--
--   This is a deterministic finite-trace benchmark application of classical single-server scheduling (cf. D. V. Lindley, 1952, doi:10.1017/S0305004100027638). It does not address parallel execution, stochastic service times, biological fidelity, or release times changed by choosing a different schedule.
-- source:
--   https://mind-upload.com/history.html

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

namespace MindUpload.DeadlineTrace

theorem serialRunDeadlineCertificate
    (n : ℕ) (start : ℤ) (arrival deadline work : ℕ → ℤ)
    (_hwork : ∀ i, i < n → work i ≤ work (i+1)) :
    (∃ finish : ℕ → ℤ, finish 0 = start ∧
      ∀ i, i < n →
        finish i + (work (i+1) - work i) ≤ finish (i+1) ∧
        arrival i + (work (i+1) - work i) ≤ finish (i+1) ∧
        finish (i+1) ≤ deadline i) ↔
    (∀ i, i < n → start + (work (i+1) - work 0) ≤ deadline i) ∧
    (∀ j i, j ≤ i → i < n →
      arrival j + (work (i+1) - work j) ≤ deadline i) := by sorry

end MindUpload.DeadlineTrace
