-- Prove2me | Theorems.hex_c8.hex_00.Thm_JSA2020_milestone2_switch_synchronization
-- name    : JSA2020.milestone2_switch_synchronization
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-11-28T10:47:07.171782+00:00
-- url     : https://prove2.me/theorems/c8009307-6a63-415d-8430-e98816ee8897
-- title:
--   Context-switch conditions under control pairing ($G_{06} \parallel S_{17} \parallel S_{07} \parallel S_{08}$)
-- statement:
--   Establishes the context-switch legality rules for `S07` and `S08` (JSA Figs. 21–22) both alone and composed with `G06` and `S17`:
--
--   1. **Ambiguity of `S07 ‖ S08` alone:** Inside scheduler context, two consecutive `localIrqDisable` events or two consecutive `preemptDisableSched` events drive `S07 ‖ S08` to $(\mathsf{disabled}, \mathsf{scheduler})$ and permit every context-switch event $k$.
--   2. **Phase invariant under control pairing:** On every reachable state $(p, i, \varphi, c)$ of $\mathcal{C}_{\mathrm{sw}} = G_{06} \parallel S_{17} \parallel S_{07} \parallel S_{08}$, `S07`'s phase satisfies $\varphi = \varphi_{\mathrm{sw}}(p, i)$ without external history assumptions.
--   3. **Exact switch biconditional:** After any legal prefix $w \in \Sigma_{\mathrm{sync}}^*$ reaching $(p, i, \varphi, c)$ in $\mathcal{C}_{\mathrm{sw}}$, every context-switch event $k$ satisfies
--
--   $$w \cdot \mathsf{switch}(k) \in L(\mathcal{C}_{\mathrm{sw}}) \iff p = \mathsf{scheduling} \land i = \mathsf{masked} \land c = \mathsf{scheduler}.$$
--
--   4. **Separation from wakeup:** Disabling preemption via thread `preempt_disable` with software IRQ masking, or disabling scheduler preemption during hardware IRQ handling, enables `sched_waking`/`sched_need_resched` in `wakeupProduct` while forbidding every context switch in $\mathcal{C}_{\mathrm{sw}}$.
--
--   This removes the need for an ad-hoc well-formedness assumption on control histories and separates wakeup admissibility from context-switch admissibility.
-- source:
--   D. B. de Oliveira, R. S. de Oliveira, and T. Cucinotta, JSA 107 (2020), Figs. 21–22, p. 24. https://retis.santannapisa.it/~tommaso/publications/Elsevier-JSA-2020.pdf#page=24 · https://github.com/kmehltretter82/linux-rv-lean/blob/5dc862ba2db754886673b00feb1d76c0ed41ae7b/LinuxRV/ThreadSync.lean#L208-L230

import Definitions.hex_0a.hex_b4.Def_JSA2020_SyncModel
open RamadgeWonham.Shared CassandrasLafortune

namespace JSA2020
theorem milestone2_switch_synchronization :
    (∀ k : SwitchEvent,
      switchProduct.run
        ([Event.rightOnly SchedulerEvent.scheduleEntry,
          Event.leftOnly SwitchControlEvent.localIrqDisable,
          Event.leftOnly SwitchControlEvent.localIrqDisable,
          Event.shared k] : List SwitchTraceEvent) =
        some (Phase.disabled, SchedContext.scheduler) ∧
      switchProduct.run
        ([Event.rightOnly SchedulerEvent.scheduleEntry,
          Event.leftOnly SwitchControlEvent.preemptDisableSched,
          Event.leftOnly SwitchControlEvent.preemptDisableSched,
          Event.shared k] : List SwitchTraceEvent) =
        some (Phase.disabled, SchedContext.scheduler)) ∧
    (∀ (w : List SyncEvent) (p : PreemptState) (i : IRQState) (ph : Phase) (c : SchedContext),
      switchWithControls.run w = some (p, i, ph, c) →
      ph = switchPhaseOf (p, i)) ∧
    (∀ (w : List SyncEvent) (k : SwitchEvent) (p : PreemptState) (i : IRQState)
        (ph : Phase) (c : SchedContext),
      switchWithControls.run w = some (p, i, ph, c) →
      ((w ++ [SyncEvent.switch k] : List SyncEvent) ∈ switchWithControls.L ↔
        p = PreemptState.scheduling ∧ i = IRQState.masked ∧ c = SchedContext.scheduler)) ∧
    (∀ (a : Notification) (k : SwitchEvent),
      wakeupProduct.run
        ([WakeupSpecEvent.preempt PreemptEvent.disable,
          WakeupSpecEvent.irq IRQEvent.localDisable,
          WakeupSpecEvent.notify a] : List WakeupSpecEvent) =
        some ((PreemptState.disabled, IRQState.masked), Phase.disabled) ∧
      switchWithControls.run
        ([SyncEvent.scheduler SchedulerEvent.scheduleEntry,
          SyncEvent.preempt PreemptEvent.disable,
          SyncEvent.irq IRQEvent.localDisable,
          SyncEvent.switch k] : List SyncEvent) = none ∧
      wakeupProduct.run
        ([WakeupSpecEvent.preempt PreemptEvent.disableSched,
          WakeupSpecEvent.irq IRQEvent.hwDisable,
          WakeupSpecEvent.notify a] : List WakeupSpecEvent) =
        some ((PreemptState.scheduling, IRQState.handling), Phase.disabled) ∧
      switchWithControls.run
        ([SyncEvent.scheduler SchedulerEvent.scheduleEntry,
          SyncEvent.preempt PreemptEvent.disableSched,
          SyncEvent.irq IRQEvent.hwDisable,
          SyncEvent.switch k] : List SyncEvent) = none) := by sorry
end JSA2020
