-- Prove2me | Theorems.hex_83.hex_a0.Thm_ChenCapacityTerminals_Exact_Sched_contract_probes_keeps_optimum
-- name    : ChenCapacityTerminals.Exact.Sched.contract_probes_keeps_optimum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:50:25.747621+00:00
-- url     : https://prove2.me/theorems/83a09e7c-945c-4d8d-a591-8d9ffc89dc34
-- title:
--   Contracting probed vertices keeps the rooted optima; the cheaper of probe and contracted optimum is optimal
-- statement:
--   This is the second half of the work-sharing argument in Section 1 of the source ("When can terminal queries share work?"): "either it has already recovered a minimum cut or an optimal sink side is disjoint from all tested vertices. In the second case we can contract those vertices to the root. ... We need no test for which alternative holds. We keep the probe results and search also among the cuts that avoid those vertices."
--
--   Let $G$ be a valid directed network on $V$ with root $r$, assume a rooted minimum sink side exists, and let $A$ be the set of probed vertices. Let $C=V\setminus(A\cup\{r\})$, and let $R$ be the contraction of $A\cup\{r\}$ to the root: vertex set $C\cup\{r\}$, keeping exactly the arcs with head in $C$ and redirecting their tails outside $C$ to $r$. Then:
--   1. if every rooted minimum sink side of $G$ is disjoint from $A$, then $R$ and $G$ have the same rooted minimum sink sides: every rooted optimum of $R$ is one of $G$, and conversely;
--   2. for every rooted sink side $X_0$ of $G$ (a probe result) and every rooted optimum $X$ of $R$, if $X_0$ is already a rooted optimum of $G$ or every rooted optimum of $G$ avoids $A$, then the cheaper of the two,
--   $$
--   \begin{cases}X_0 & \text{if } f_G(X_0)\le f_G(X),\\ X & \text{otherwise,}\end{cases}
--   $$
--   is a rooted minimum sink side of $G$.
--
--   Together with the probe dichotomy, the second part shows that comparing the cheapest probe shore with the optimum of the contracted network is always correct.
--
--   **Formalization Note.** Rooted sides and optima are `RootSide` and `OptimalRoot`, and $f$ is the mission's `cut`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 1, paragraph 'When can terminal queries share work?': 'In the second case we can contract those vertices to the root ... We need no test for which alternative holds. We keep the probe results and search also among the cuts that avoid those vertices.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Sched

theorem contract_probes_keeps_optimum (G : Network) (hV : G.Valid) (r : ℕ) (A : Finset ℕ)
    (S0 : Finset ℕ) (hS0 : OptimalRoot G r S0) :
    -- contract the probed vertices A, together with r, to the root
    let C : Finset ℕ := G.vertices \ (A ∪ {r})
    let R : Network := ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩
    -- if every rooted optimum avoids A, the contraction has exactly the same rooted optima ...
    ((∀ S, OptimalRoot G r S → Disjoint S A) →
      (∀ X, OptimalRoot R r X → OptimalRoot G r X) ∧ (∀ S, OptimalRoot G r S → OptimalRoot R r S)) ∧
    -- ... so, without testing which case holds, the cheaper of a probe shore X0 and a
    -- contracted optimum X is a rooted optimum of G, whenever X0 is already optimal
    -- or every rooted optimum avoids A
    (∀ X0 X, RootSide G r X0 → OptimalRoot R r X →
      (OptimalRoot G r X0 ∨ ∀ S, OptimalRoot G r S → Disjoint S A) →
      OptimalRoot G r (if cut G X0 ≤ cut G X then X0 else X)) := by sorry

end ChenCapacityTerminals.Exact.Sched
