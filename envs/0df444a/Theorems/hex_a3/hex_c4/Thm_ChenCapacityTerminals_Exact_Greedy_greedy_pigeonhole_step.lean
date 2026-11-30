-- Prove2me | Theorems.hex_a3.hex_c4.Thm_ChenCapacityTerminals_Exact_Greedy_greedy_pigeonhole_step
-- name    : ChenCapacityTerminals.Exact.Greedy.greedy_pigeonhole_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:22:07.663137+00:00
-- url     : https://prove2.me/theorems/a3c4d62f-8188-506f-8079-9164cb22719d
-- title:
--   Lemma 2.2: some vertex hits $\ge hd/n$ of $h$ uncovered $d$-groups, so $h'n\le h(n-d)$
-- statement:
--   This is the pigeonhole step of the greedy hitting set in the proof of Lemma 2.2.
--
--   Let $V$ be a nonempty vertex set with $n$ elements, and let $\mathcal G$ be a family of $h$ uncovered full groups, each consisting of exactly $d$ vertices (tails). Then some vertex $v$ hits at least $hd/n$ of the groups:
--   $$h\,d\le n\cdot\#\{G\in\mathcal G:\ v\in G\}.$$
--   Consequently, after greedily choosing such a vertex, the number $h'$ of still-uncovered groups satisfies
--   $$h'\,n\le h\,(n-d).$$
--
--   This is the per-round decay that the geometric bound on the number of greedy choices, $O((n/d)\log(2+m))$, iterates.
--
--   In the paper: "With $h$ full groups still uncovered their $hd$ incidences give a vertex that hits at least $hd/n$ groups. Geometric decay gives the asserted size."
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2.2, proof of Lemma 2.2: 'With h full groups still uncovered their hd incidences give a vertex that hits at least hd/n groups. Geometric decay gives the asserted size.'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Greedy

open Finset in
theorem greedy_pigeonhole_step {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (d : ℕ)
    (groups : Finset (Finset V)) (hcard : ∀ G ∈ groups, G.card = d) :
    -- some vertex hits at least h d / n of the h uncovered full groups ...
    ∃ v : V, groups.card * d ≤ Fintype.card V * (groups.filter fun G => v ∈ G).card ∧
      -- ... so choosing it leaves h' groups with h' n ≤ h (n - d)
      (groups.filter fun G => v ∉ G).card * Fintype.card V ≤
        groups.card * (Fintype.card V - d) := by sorry

end ChenCapacityTerminals.Exact.Greedy
