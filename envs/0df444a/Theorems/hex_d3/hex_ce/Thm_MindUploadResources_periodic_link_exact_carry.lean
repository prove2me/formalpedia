-- Prove2me | Theorems.hex_d3.hex_ce.Thm_MindUploadResources_periodic_link_exact_carry
-- name    : MindUploadResources.periodic_link_exact_carry
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T16:44:09.716986+00:00
-- url     : https://prove2.me/theorems/d3ce8adc-ebbf-5d45-ab2a-3a4196defe42
-- title:
--   Exact communication backlog carried across repetitions of a simulation trace
-- statement:
--   Consider a deterministic, initially empty communication link in a distributed simulation benchmark. In each slot, the link receives a fixed amount of work before serving up to its available capacity in that slot. Unused capacity expires. The resulting queue update is $q\mapsto\max(0,q+x)$, where integer $x$ is arrivals minus capacity. Take a finite trace of such net loads and repeat the same ordered trace without emptying the queue between repetitions.
--
--   Write $S$ for the total net load in one trace and $B$ for the queue left after one trace started empty. For every $k\ge0$, prove that the carry at the end of $k+1$ repetitions is
--   $$B+k\max(0,S).$$
--   Consequently for $S\le0$ every repeat after the first starts in the same state, so an exact peak queue bound for this repeated benchmark is obtained from the first two repetitions. For $S>0$, no fixed buffer can absorb all repetitions without changing the workload or service model. This is a deterministic periodic replay certificate, not a throughput guarantee for variable traces, actual cluster measurements, or a model of network protocol overhead.
-- source:
--   mind-upload.com, Current progress and the remaining distance to 2050, task R09: measure memory, communication, energy and speed at the model's required level, https://mind-upload.com/history.html . Reflected single-server workload recursion background: D. V. Lindley (1952), https://doi.org/10.1017/S0305004100027638 . The periodic replay formula specializes the queue model to a synthetic benchmark; it is not a claim of a new general queueing theorem or an empirical result.

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

namespace MindUploadResources

def runLink (q : ℤ) (loads : List ℤ) : ℤ :=
  loads.foldl (fun b x => max 0 (b + x)) q

end MindUploadResources

namespace MindUploadResources
theorem periodic_link_exact_carry
    (period : List ℤ) (k : ℕ) :
    ((fun q => runLink q period)^[k+1] 0) =
      runLink 0 period + (k : ℤ) * max 0 period.sum := by sorry
end MindUploadResources
