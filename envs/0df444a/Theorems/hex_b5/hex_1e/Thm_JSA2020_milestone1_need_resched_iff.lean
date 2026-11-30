-- Prove2me | Theorems.hex_b5.hex_1e.Thm_JSA2020_milestone1_need_resched_iff
-- name    : JSA2020.milestone1_need_resched_iff
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-11-28T12:20:05.983063+00:00
-- url     : https://prove2.me/theorems/b51e2265-4003-59b4-9310-29c1f2530b02
-- title:
--   Exact enabling condition for $\mathsf{sched\_need\_resched}$
-- statement:
--   For every reachable state $(p, i, s)$ of the full wakeup product $G_{06} \parallel S_{17} \parallel S_{02}$, the event $\mathsf{sched\_need\_resched}$ has exactly the same enabling condition as $\mathsf{sched\_waking}$:
--
--   $$
--   \mathsf{sched\_need\_resched} \text{ enabled at } (p, i, s)
--   \;\iff\; p \neq \mathsf{enabled} \land i \neq \mathsf{noIRQ},
--   $$
--
--   and whenever enabled it is a self-loop. The same four of the nine reachable states enable the event and the other five block it. The two notification labels are co-enabled at every reachable state, though the theorem does not require them to occur together. As with the waking condition, this is a statement about the historical three-automaton composition, not about need-resched flag persistence or modern kernel behavior.
-- source:
--   ISORC 2019 Fig. 11 & JSA 2020 Fig. 18 (pp. 23-24). https://retis.santannapisa.it/~tommaso/publications/Elsevier-JSA-2020.pdf#page=23 . https://github.com/kmehltretter82/linux-rv-lean/blob/main/LinuxRV/ThreadSync.lean

import Definitions.hex_0a.hex_b4.Def_JSA2020_SyncModel
import Definitions.hex_6f.hex_d1.Def_JSA2020_WakeupM1
open RamadgeWonham.Shared CassandrasLafortune

namespace JSA2020
theorem milestone1_need_resched_iff :
    (∀ q : WakeupControls × Phase, wakeupReachable q →
      ((∃ q', wakeupProduct.δ (WakeupSpecEvent.notify Notification.needResched) q = some q') ↔
        wakeupGuard q.1)) ∧
    (∀ q q' : WakeupControls × Phase, wakeupReachable q →
      wakeupProduct.δ (WakeupSpecEvent.notify Notification.needResched) q = some q' → q' = q) := by sorry
end JSA2020
