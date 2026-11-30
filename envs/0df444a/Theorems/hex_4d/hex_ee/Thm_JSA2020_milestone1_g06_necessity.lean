-- Prove2me | Theorems.hex_4d.hex_ee.Thm_JSA2020_milestone1_g06_necessity
-- name    : JSA2020.milestone1_g06_necessity
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-11-28T12:20:18.710047+00:00
-- url     : https://prove2.me/theorems/4dee23f6-61f5-52bc-957a-df765ddb099c
-- title:
--   Necessity of $G_{06}$: the double preemption-disable counterexample
-- statement:
--   The preemption-protocol automaton $G_{06}$ is necessary: without it, the composition $S_{17} \parallel S_{02}$ admits the erroneous trace
--
--   $$
--   \mathsf{preempt}(\mathsf{disable}) \cdot \mathsf{preempt}(\mathsf{disableSched}) \cdot \mathsf{notify}(a)
--   $$
--
--   for $a \in \{\mathsf{waking}, \mathsf{needResched}\}$: $S_{02}$ counts both preemption disables, reaching $\mathsf{disabled}$, so both notifications execute while IRQs remain $\mathsf{noIRQ}$ — again a false guard situation. The full product rejects the second disable because $\mathsf{disableSched}$ is undefined in $\mathsf{disabled}$ (scheduler preemption disabling requires the $\mathsf{enabled}$ state). $G_{06}$ also enforces matched enable operations: the trace $\mathsf{preempt}(\mathsf{disableSched}) \cdot \mathsf{preempt}(\mathsf{enable})$ executes in $S_{17} \parallel S_{02}$ (returning to the initial phase) but is rejected by the full product, where $\mathsf{scheduling}$ requires $\mathsf{enableSched}$.
--
--   Formally: (i) the three-event trace executes in $S_{17} \parallel S_{02}$ for both notifications, (ii) the one-event prefix executes in the full product, (iii) the two- and three-event extensions are rejected, (iv) the mismatched-enable trace is accepted without $G_{06}$ and rejected by the full product, (v) $L(G_{06} \parallel S_{17} \parallel S_{02}) \subseteq L(S_{17} \parallel S_{02})$, and (vi) the inclusion is strict.
-- source:
--   ISORC 2019 Fig. 10 & JSA 2020 Fig. 17 (pp. 23-24). https://retis.santannapisa.it/~tommaso/publications/Elsevier-JSA-2020.pdf#page=23 . https://github.com/kmehltretter82/linux-rv-lean/blob/main/LinuxRV/ThreadSync.lean

import Definitions.hex_0a.hex_b4.Def_JSA2020_SyncModel
import Definitions.hex_6f.hex_d1.Def_JSA2020_WakeupM1
open RamadgeWonham.Shared CassandrasLafortune

namespace JSA2020
theorem milestone1_g06_necessity :
    (∀ a : Notification,
      wakeupExecWithoutG06
        [WakeupSpecEvent.preempt PreemptEvent.disable, WakeupSpecEvent.preempt PreemptEvent.disableSched,
         WakeupSpecEvent.notify a]) ∧
    wakeupExec [WakeupSpecEvent.preempt PreemptEvent.disable] ∧
    ¬ wakeupExec
        [WakeupSpecEvent.preempt PreemptEvent.disable, WakeupSpecEvent.preempt PreemptEvent.disableSched] ∧
    (∀ a : Notification,
      ¬ wakeupExec
        [WakeupSpecEvent.preempt PreemptEvent.disable, WakeupSpecEvent.preempt PreemptEvent.disableSched,
         WakeupSpecEvent.notify a]) ∧
    wakeupExecWithoutG06
      [WakeupSpecEvent.preempt PreemptEvent.disableSched, WakeupSpecEvent.preempt PreemptEvent.enable] ∧
    ¬ wakeupExec
      [WakeupSpecEvent.preempt PreemptEvent.disableSched, WakeupSpecEvent.preempt PreemptEvent.enable] ∧
    (∀ w : List WakeupSpecEvent, wakeupExec w → wakeupExecWithoutG06 w) ∧
    (∃ w : List WakeupSpecEvent, wakeupExecWithoutG06 w ∧ ¬ wakeupExec w) := by sorry
end JSA2020
