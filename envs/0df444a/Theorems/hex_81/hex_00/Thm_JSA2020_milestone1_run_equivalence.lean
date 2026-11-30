-- Prove2me | Theorems.hex_81.hex_00.Thm_JSA2020_milestone1_run_equivalence
-- name    : JSA2020.milestone1_run_equivalence
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-11-28T12:20:43.250277+00:00
-- url     : https://prove2.me/theorems/81004fcb-2e79-447f-ac41-8b6202e0fda1
-- title:
--   Exact run equivalence of the wakeup product and the 9-state guarded monitor
-- statement:
--   The 27-state wakeup product $\mathcal P = G_{06} \parallel S_{17} \parallel S_{02}$ and the independently defined 9-state guarded monitor $\mathcal G$ (states $P \times I$, notifications self-looping exactly when $p \neq \mathsf{enabled} \land i \neq \mathsf{noIRQ}$) are isomorphic as initialized labeled transition systems on their reachable part.
--
--   Let $\iota(q) = (q, \varphi(q))$ be the lift (embedding the control pair into the consistent triple) and $\pi(q, s) = q$ the projection. The theorem asserts, for every finite word $w \in \Sigma_W^*$:
--
--   1. $\iota(\mathcal G.q_0) = \mathcal P.q_0$ and $\pi(\iota(q)) = q$;
--   2. every reachable product state is consistent, so $\iota(\pi(q, s)) = (q, s)$ on the reachable part;
--   3. one-step correspondence including rejection:
--   $$\delta_{\mathcal P}(e, \iota(q)) = \iota(q') \iff \delta_{\mathcal G}(e, q) = q';$$
--   4. run-level equality $\hat\delta_{\mathcal P}(w) = \hat\iota(\hat\delta_{\mathcal G}(w))$, which transfers both success and failure (the `map` equation makes the undefined case propagate);
--   5. endpoint correspondence for every word and every product state:
--   $$\hat\delta_{\mathcal P}(w) = (q, s) \iff s = \varphi(q) \land \hat\delta_{\mathcal G}(w) = q;$$
--   6. generated-language equality $L(\mathcal P) = L(\mathcal G)$.
--
--   This is the exact run equivalence claimed by the milestone: the guarded monitor is not an approximation but the canonical 9-state image of the product.
-- source:
--   ISORC 2019 Figs. 10-12 (p. 7) & JSA 2020 Figs. 17-19 (pp. 23-24). https://retis.santannapisa.it/~tommaso/publications/Elsevier-JSA-2020.pdf#page=23 . https://github.com/kmehltretter82/linux-rv-lean/blob/main/LinuxRV/ThreadSync.lean

import Definitions.hex_0a.hex_b4.Def_JSA2020_SyncModel
import Definitions.hex_6f.hex_d1.Def_JSA2020_WakeupM1
open RamadgeWonham.Shared CassandrasLafortune

namespace JSA2020
theorem milestone1_run_equivalence :
    wakeupLift wakeupGuarded.q0 = wakeupProduct.q0 ∧
    (∀ s : WakeupControls, wakeupProj (wakeupLift s) = s) ∧
    (∀ q : WakeupControls × Phase, wakeupReachable q → wakeupLift (wakeupProj q) = q) ∧
    (∀ s t : WakeupControls, ∀ e : WakeupSpecEvent,
      wakeupProduct.δ e (wakeupLift s) = some (wakeupLift t) ↔
        wakeupGuarded.δ e s = some t) ∧
    (∀ w : List WakeupSpecEvent,
      wakeupProduct.run w = (wakeupGuarded.run w).map wakeupLift) ∧
    (∀ w : List WakeupSpecEvent, ∀ q : WakeupControls × Phase,
      wakeupProduct.run w = some q ↔
        wakeupConsistent q ∧ wakeupGuarded.run w = some (wakeupProj q)) ∧
    (∀ w : List WakeupSpecEvent, wakeupExec w ↔ wakeupGuardedExec w) := by sorry
end JSA2020
