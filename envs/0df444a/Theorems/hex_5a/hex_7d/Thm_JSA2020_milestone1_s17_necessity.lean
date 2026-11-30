-- Prove2me | Theorems.hex_5a.hex_7d.Thm_JSA2020_milestone1_s17_necessity
-- name    : JSA2020.milestone1_s17_necessity
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-11-28T12:20:05.556875+00:00
-- url     : https://prove2.me/theorems/5a7ddf37-b12a-5340-9902-25e5ac7a4653
-- title:
--   Necessity of $S_{17}$: the double IRQ-disable counterexample
-- statement:
--   The synchronization automaton $S_{17}$ (software masking vs. hardware handling as mutually exclusive branches from $\mathsf{noIRQ}$) is necessary: without it, the composition $G_{06} \parallel S_{02}$ admits the erroneous trace
--
--   $$
--   \mathsf{irq}(\mathsf{localDisable}) \cdot \mathsf{irq}(\mathsf{hwDisable}) \cdot \mathsf{notify}(a)
--   $$
--
--   for $a \in \{\mathsf{waking}, \mathsf{needResched}\}$: $S_{02}$'s counter accepts both IRQ disables, reaching $\mathsf{disabled}$, so both notifications execute while preemption is still $\mathsf{enabled}$ — a false guard situation. The full product $G_{06} \parallel S_{17} \parallel S_{02}$ accepts the first event but rejects the second: $\mathsf{hwDisable}$ is undefined in $\mathsf{masked}$.
--
--   Formally: the theorem asserts (i) the three-event trace executes in $G_{06} \parallel S_{02}$ for both notifications, (ii) the one-event prefix executes in the full product, (iii) the two- and three-event extensions are rejected by the full product, (iv) every executable full-product trace remains executable after removing $S_{17}$, i.e. $L(G_{06} \parallel S_{17} \parallel S_{02}) \subseteq L(G_{06} \parallel S_{02})$, and (v) the inclusion is strict, witnessed by the double IRQ-disable trace. The common 10-event alphabet is preserved when removing the component.
-- source:
--   ISORC 2019 Fig. 12 & JSA 2020 Fig. 19 (p. 24), which motivates S17 by exactly this double IRQ-disable scenario. https://retis.santannapisa.it/~tommaso/publications/Elsevier-JSA-2020.pdf#page=24 . https://github.com/kmehltretter82/linux-rv-lean/blob/main/LinuxRV/ThreadSync.lean

import Definitions.hex_0a.hex_b4.Def_JSA2020_SyncModel
import Definitions.hex_6f.hex_d1.Def_JSA2020_WakeupM1
open RamadgeWonham.Shared CassandrasLafortune

namespace JSA2020
theorem milestone1_s17_necessity :
    (∀ a : Notification,
      wakeupExecWithoutS17
        [WakeupSpecEvent.irq IRQEvent.localDisable, WakeupSpecEvent.irq IRQEvent.hwDisable,
         WakeupSpecEvent.notify a]) ∧
    wakeupExec [WakeupSpecEvent.irq IRQEvent.localDisable] ∧
    ¬ wakeupExec
        [WakeupSpecEvent.irq IRQEvent.localDisable, WakeupSpecEvent.irq IRQEvent.hwDisable] ∧
    (∀ a : Notification,
      ¬ wakeupExec
        [WakeupSpecEvent.irq IRQEvent.localDisable, WakeupSpecEvent.irq IRQEvent.hwDisable,
         WakeupSpecEvent.notify a]) ∧
    (∀ w : List WakeupSpecEvent, wakeupExec w → wakeupExecWithoutS17 w) ∧
    (∃ w : List WakeupSpecEvent, wakeupExecWithoutS17 w ∧ ¬ wakeupExec w) := by sorry
end JSA2020
