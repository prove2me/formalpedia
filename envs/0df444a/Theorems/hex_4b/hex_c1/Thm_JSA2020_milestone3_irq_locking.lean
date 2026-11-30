-- Prove2me | Theorems.hex_4b.hex_c1.Thm_JSA2020_milestone3_irq_locking
-- name    : JSA2020.milestone3_irq_locking
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-11-28T10:47:48.70605+00:00
-- url     : https://prove2.me/theorems/4bc1d9a7-7889-4030-97a7-67d1c6daae93
-- title:
--   IRQ-locking restrictions and IRQ-handler exclusion ($S_{12} \parallel S_{22}$)
-- statement:
--   Characterizes the IRQ-locking specifications `S12` and `S22` (JSA Figs. 33–34) and their parallel composition $\mathcal{P}_{\mathrm{lk}} = S_{12} \parallel S_{22}$:
--
--   1. **Exact $3$-state correspondence with `S17`:** A pair $(u, v) \in \mathbb{B} \times \mathbb{B}$ is reachable in $\mathcal{P}_{\mathrm{lk}}$ iff $(u, v) = (\mathsf{irqActive}(i), \mathsf{irqMaskedOrActive}(i))$ for some $i \in \{\mathsf{noIRQ}, \mathsf{masked}, \mathsf{handling}\}$, ruling out $(\mathsf{true}, \mathsf{false})$.
--   2. **Lock legality:** After any legal prefix $w$ reaching $(u, v)$ in $\mathcal{P}_{\mathrm{lk}}$, all $12$ lock events ($\{\mathsf{mutex}, \mathsf{read}, \mathsf{write}\} \times \{\mathsf{lock}, \mathsf{blocked}, \mathsf{acquired}, \mathsf{abandon}\}$) satisfy
--
--   $$w \cdot \mathsf{shared}(\mathsf{lock}(k, a)) \in L(\mathcal{P}_{\mathrm{lk}}) \iff u = \mathsf{false} \land v = \mathsf{false}.$$
--
--   3. **Separation of `S22` from `S12`:** After software IRQ masking (`localDisable`), `S12` alone stays in $\mathsf{false}$ and accepts every lock event, whereas $\mathcal{P}_{\mathrm{lk}}$ rejects it.
--   4. **Hardware-IRQ handler exclusion in `S12`:** In state $\mathsf{true}$ (inside hardware IRQ handling), `S12` rejects all $11$ scheduling labels, all $12$ lock labels, `localDisable`, `localEnable`, and `hwDisable`.
--
--   This establishes the locking and handler-exclusion constraints that synchronize with `S17` and `S08` in the unified model.
-- source:
--   D. B. de Oliveira, R. S. de Oliveira, and T. Cucinotta, JSA 107 (2020), §5.2.3, Figs. 33–34, pp. 31–32. https://retis.santannapisa.it/~tommaso/publications/Elsevier-JSA-2020.pdf#page=31 · https://github.com/kmehltretter82/linux-rv-lean/blob/5dc862ba2db754886673b00feb1d76c0ed41ae7b/LinuxRV/ThreadSync.lean#L299-L313

import Definitions.hex_0a.hex_b4.Def_JSA2020_SyncModel
open RamadgeWonham.Shared CassandrasLafortune

namespace JSA2020
theorem milestone3_irq_locking :
    (∀ active masked : Bool,
      (∃ w : List IRQLockTraceEvent, irqLockProduct.run w = some (active, masked)) ↔
        ∃ i : IRQState, active = irqActive i ∧ masked = irqMaskedOrActive i) ∧
    (∀ (w : List IRQLockTraceEvent) (active masked : Bool) (k : LockKind) (a : LockAction),
      irqLockProduct.run w = some (active, masked) →
      ((w ++ [Event.shared (IRQSharedEvent.lock k a)] : List IRQLockTraceEvent) ∈
          irqLockProduct.L ↔
        active = false ∧ masked = false)) ∧
    (∀ (k : LockKind) (a : LockAction),
      s12.run ([Sum.inr (IRQSharedEvent.irq IRQEvent.localDisable),
                Sum.inr (IRQSharedEvent.lock k a)] :
                List (S12SchedulingEvent ⊕ IRQSharedEvent)) = some false ∧
      irqLockProduct.run
        ([Event.shared (IRQSharedEvent.irq IRQEvent.localDisable),
          Event.shared (IRQSharedEvent.lock k a)] : List IRQLockTraceEvent) = none) ∧
    ((∀ e : S12SchedulingEvent, s12.δ (Sum.inl e) true = none) ∧
      (∀ (k : LockKind) (a : LockAction),
        s12.δ (Sum.inr (IRQSharedEvent.lock k a)) true = none) ∧
      s12.δ (Sum.inr (IRQSharedEvent.irq IRQEvent.localDisable)) true = none ∧
      s12.δ (Sum.inr (IRQSharedEvent.irq IRQEvent.localEnable)) true = none ∧
      s12.δ (Sum.inr (IRQSharedEvent.irq IRQEvent.hwDisable)) true = none) := by sorry
end JSA2020
