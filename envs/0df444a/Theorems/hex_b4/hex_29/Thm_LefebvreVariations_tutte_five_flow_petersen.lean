-- Prove2me | Theorems.hex_b4.hex_29.Thm_LefebvreVariations_tutte_five_flow_petersen
-- name    : LefebvreVariations.tutte_five_flow_petersen
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:32:12.991388+00:00
-- url     : https://prove2.me/theorems/b429e470-d017-5be0-ba71-ac24be8b3171
-- title:
--   Lefebvre's variations, No. 315 — on a theme by Tutte: the Petersen graph has a nowhere-zero 5-flow
-- statement:
--   $$\text{the Petersen graph admits an orientation and a map }\varphi:E\to\mathbb Z/5\mathbb Z\setminus\{0\}\text{ with }\sum_{e\ \text{into }v}\varphi(e)=\sum_{e\ \text{out of }v}\varphi(e)\ \text{ for every vertex }v.$$
--
--   That is, the Petersen graph (a cubic graph on $10$ vertices with $15$ edges, a snark with no nowhere-zero 4-flow, so 5 is its exact flow number) has a nowhere-zero $5$-flow, as Tutte's $5$-flow conjecture predicts for every bridgeless graph. The statement is a finite check: a prover can exhibit an explicit orientation and edge labels in $\{1,2,3,4\}$.
--
--   **Formalization Note** The graph `G : SimpleGraph (Fin 10)` is pinned down by an explicit adjacency description `hG`, and the conclusion is the parent's nowhere-zero $5$-flow condition verbatim (an orientation `orient : G.edgeSet → Bool` and `flow : G.edgeSet → ZMod 5` nonzero everywhere, with conservation at each vertex). The bridgeless hypothesis of the parent is not needed because the graph is fixed and bridgeless.
--
--   **Why this is a variation.** This is a variation of the open Tutte 5-flow conjecture (platform problem tutte_5_flow_conjecture), instantiated in the parent's own formulation (orientation plus a ZMod 5 flow with conservation) at a fixed Petersen graph, a snark with no nowhere-zero 4-flow, so 5 is its exact flow number. A prover has to exhibit a concrete orientation and edge labelling and check conservation at all 10 vertices. It is a genuine finite special case: the parent statement specialised to the Petersen graph (which is bridgeless, so the hypothesis holds) implies it; the converse does not hold. The flow was verified here by an independent exact check (conservation mod 5 at every vertex, all labels in 1..4), and the graph was checked to be cubic and not 3-edge-colourable, i.e. a snark.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   W. T. Tutte, A contribution to the theory of chromatic polynomials (1954), the 5-flow conjecture (cited from memory); that the Petersen graph has no nowhere-zero 4-flow but has a 5-flow is classical (cited from memory). The 5-flow was found and checked here by a computer search (conservation and nonvanishing verified).

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem tutte_five_flow_petersen (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (hG : ∀ a b : Fin 10, G.Adj a b ↔
      ((a.val < 5 ∧ b.val < 5 ∧ (b.val = (a.val + 1) % 5 ∨ a.val = (b.val + 1) % 5)) ∨
       (5 ≤ a.val ∧ 5 ≤ b.val ∧
         ((b.val - 5) = ((a.val - 5) + 2) % 5 ∨ (a.val - 5) = ((b.val - 5) + 2) % 5)) ∨
       (a.val < 5 ∧ b.val = a.val + 5) ∨ (b.val < 5 ∧ a.val = b.val + 5))) :
    ∃ (orient : G.edgeSet → Bool) (flow : G.edgeSet → ZMod 5),
      (∀ e, flow e ≠ 0) ∧
      ∀ v : Fin 10,
        ∑ e : G.edgeSet, (if orient e = true ∧ e.val.out.2 = v then flow e
          else if orient e = false ∧ e.val.out.1 = v then flow e else 0) =
        ∑ e : G.edgeSet, (if orient e = true ∧ e.val.out.1 = v then flow e
          else if orient e = false ∧ e.val.out.2 = v then flow e else 0) := by
  sorry

end LefebvreVariations
