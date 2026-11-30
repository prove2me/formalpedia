-- Prove2me | Theorems.hex_ca.hex_5c.Thm_JSA2020_milestone1_waking_iff
-- name    : JSA2020.milestone1_waking_iff
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-11-28T12:20:30.155585+00:00
-- url     : https://prove2.me/theorems/ca5cb258-d3d7-4095-ae2f-73bd2104a4f3
-- title:
--   Exact enabling condition for $\mathsf{sched\_waking}$
-- statement:
--   For every reachable state $(p, i, s)$ of the full wakeup product $G_{06} \parallel S_{17} \parallel S_{02}$, the event $\mathsf{sched\_waking}$ is enabled exactly when preemption is disabled (in thread code or for scheduling) and IRQs are masked or being handled:
--
--   $$
--   \mathsf{sched\_waking} \text{ enabled at } (p, i, s)
--   \;\iff\; p \neq \mathsf{enabled} \land i \neq \mathsf{noIRQ},
--   $$
--
--   and whenever it is enabled it is a self-loop: $\delta_{\mathcal P}(\mathsf{sched\_waking}, (p, i, s)) = (p, i, s)$.
--
--   Exactly four of the nine reachable states enable the event — $\mathsf{(disabled, masked, disabled)}$, $\mathsf{(disabled, handling, disabled)}$, $\mathsf{(scheduling, masked, disabled)}$, $\mathsf{(scheduling, handling, disabled)}$ — and the other five block it. This is the enabling half of the synchronization law from the paper; the theorem is stated for this historical sub-composition only and does not claim sufficiency in the full paper-wide composition or in real Linux.
-- source:
--   ISORC 2019 Fig. 11 & JSA 2020 Fig. 18 (pp. 23-24). https://retis.santannapisa.it/~tommaso/publications/Elsevier-JSA-2020.pdf#page=23 . https://github.com/kmehltretter82/linux-rv-lean/blob/main/LinuxRV/ThreadSync.lean

import Definitions.hex_0a.hex_b4.Def_JSA2020_SyncModel
import Definitions.hex_6f.hex_d1.Def_JSA2020_WakeupM1
open RamadgeWonham.Shared CassandrasLafortune

namespace JSA2020
theorem milestone1_waking_iff :
    (∀ q : WakeupControls × Phase, wakeupReachable q →
      ((∃ q', wakeupProduct.δ (WakeupSpecEvent.notify Notification.waking) q = some q') ↔
        wakeupGuard q.1)) ∧
    (∀ q q' : WakeupControls × Phase, wakeupReachable q →
      wakeupProduct.δ (WakeupSpecEvent.notify Notification.waking) q = some q' → q' = q) := by sorry
end JSA2020
