-- Prove2me | Theorems.hex_a5.hex_0e.Thm_JSA2020_milestone1_wakeup_synchronization
-- name    : JSA2020.milestone1_wakeup_synchronization
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-11-28T10:45:00.89118+00:00
-- url     : https://prove2.me/theorems/a50e25f3-bab4-411b-b807-bef5d348fac6
-- title:
--   Wakeup and need-resched synchronization ($G_{06} \parallel S_{17} \parallel S_{02}$)
-- statement:
--   Characterizes the synchronous wakeup and reschedule sub-model $\mathcal{P}_{\mathrm{wk}} = G_{06} \parallel S_{17} \parallel S_{02}$ over the $10$-event alphabet $\Sigma_W$ (ISORC Figs. 10–12 / JSA Figs. 17–19):
--
--   1. **Run equivalence:** For every finite word $w \in \Sigma_W^*$, the run of $\mathcal{P}_{\mathrm{wk}}$ agrees with the direct $9$-state guarded monitor $\mathcal{W}$ paired with the phase map $\varphi_{\mathrm{wk}} : P \times I \to \Phi$:
--
--   $$\hat{\delta}_{\mathcal{P}_{\mathrm{wk}}}(w) = \bigl(\hat{\delta}_{\mathcal{W}}(w)\bigr).\mathrm{map}\bigl(q \mapsto (q, \varphi_{\mathrm{wk}}(q))\bigr).$$
--
--   2. **Exact $9/27$ reachability:** A state $(q, s) \in (P \times I) \times \Phi$ is reachable in $\mathcal{P}_{\mathrm{wk}}$ iff $\varphi_{\mathrm{wk}}(q) = s$.
--   3. **Notification legality:** After any legal prefix $w$ reaching $((p, i), s)$, appending $\mathsf{notify}(a)$ ($a \in \{\mathsf{waking}, \mathsf{needResched}\}$) remains in $L(\mathcal{P}_{\mathrm{wk}})$ iff $p \neq \mathsf{enabled} \land i \neq \mathsf{noIRQ}$.
--   4. **Necessity of supporting automata:** In isolation, $S_{02}$ accepts both $[\mathsf{localDisable}, \mathsf{hwDisable}, \mathsf{notify}(a)]$ (rejected by $S_{17}$) and $[\mathsf{disable}, \mathsf{disableSched}, \mathsf{notify}(a)]$ (rejected by $G_{06}$).
--
--   This establishes that $S_{02}$'s counting phase faithfully captures both preemption disabling and IRQ masking/handling once paired with $G_{06}$ and $S_{17}$.
-- source:
--   D. B. de Oliveira, R. S. de Oliveira, and T. Cucinotta, ISORC 2019 (Figs. 10–12, p. 7) & JSA 107 (2020, Figs. 17–19, pp. 23–24). https://retis.santannapisa.it/~tommaso/publications/Elsevier-JSA-2020.pdf#page=23 · https://github.com/kmehltretter82/linux-rv-lean/blob/5dc862ba2db754886673b00feb1d76c0ed41ae7b/LinuxRV/ThreadSync.lean#L109-L119

import Definitions.hex_0a.hex_b4.Def_JSA2020_SyncModel
open RamadgeWonham.Shared CassandrasLafortune

namespace JSA2020
theorem milestone1_wakeup_synchronization :
    (∀ w : List WakeupSpecEvent,
      wakeupProduct.run w = (wakeupGuarded.run w).map withWakeupPhase) ∧
    (∀ (q : WakeupControls) (s : Phase),
      (∃ w : List WakeupSpecEvent, wakeupProduct.run w = some (q, s)) ↔
        wakeupPhaseOf q = s) ∧
    (∀ (w : List WakeupSpecEvent) (q : WakeupControls) (s : Phase) (a : Notification),
      wakeupProduct.run w = some (q, s) →
      ((w ++ [WakeupSpecEvent.notify a] : List WakeupSpecEvent) ∈ wakeupProduct.L ↔
        q.1 ≠ PreemptState.enabled ∧ q.2 ≠ IRQState.noIRQ)) ∧
    (∀ a : Notification,
      s02.run ([WakeupSpecEvent.irq IRQEvent.localDisable,
                WakeupSpecEvent.irq IRQEvent.hwDisable,
                WakeupSpecEvent.notify a] : List WakeupSpecEvent) = some Phase.disabled ∧
      s17.run ([IRQEvent.localDisable, IRQEvent.hwDisable] : List IRQEvent) = none ∧
      s02.run ([WakeupSpecEvent.preempt PreemptEvent.disable,
                WakeupSpecEvent.preempt PreemptEvent.disableSched,
                WakeupSpecEvent.notify a] : List WakeupSpecEvent) = some Phase.disabled ∧
      g06.run ([PreemptEvent.disable, PreemptEvent.disableSched] : List PreemptEvent) = none) := by sorry
end JSA2020
