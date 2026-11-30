-- Prove2me | Theorems.hex_5c.hex_01.Thm_LefebvreVariations_tutte_five_flow_flower_snark_five
-- name    : LefebvreVariations.tutte_five_flow_flower_snark_five
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:32:30.458358+00:00
-- url     : https://prove2.me/theorems/5c01a313-1575-45de-9b16-4af52efe5b94
-- title:
--   Lefebvre's variations, No. 317 — on a theme by Tutte: the flower snark J5 has a nowhere-zero 5-flow
-- statement:
--   $$\text{the flower snark $J_5$ admits an orientation and a map }\varphi:E\to\mathbb Z/5\mathbb Z\setminus\{0\}\text{ with }\sum_{e\ \text{into }v}\varphi(e)=\sum_{e\ \text{out of }v}\varphi(e)\ \text{ for every vertex }v.$$
--
--   That is, the flower snark $J_5$ (a cubic graph on $20$ vertices with $30$ edges, a snark with no nowhere-zero 4-flow, built from five claws joined by a pentagon and a 10-cycle) has a nowhere-zero $5$-flow, as Tutte's $5$-flow conjecture predicts for every bridgeless graph. The statement is a finite check: a prover can exhibit an explicit orientation and edge labels in $\{1,2,3,4\}$.
--
--   **Formalization Note** The graph `G : SimpleGraph (Fin 20)` is pinned down by an explicit adjacency description `hG`, and the conclusion is the parent's nowhere-zero $5$-flow condition verbatim (an orientation `orient : G.edgeSet → Bool` and `flow : G.edgeSet → ZMod 5` nonzero everywhere, with conservation at each vertex). The bridgeless hypothesis of the parent is not needed because the graph is fixed and bridgeless.
--
--   **Why this is a variation.** This is a variation of the open Tutte 5-flow conjecture (platform problem tutte_5_flow_conjecture), instantiated in the parent's own formulation (orientation plus a ZMod 5 flow with conservation) at a fixed flower snark $J_5$, a snark with no nowhere-zero 4-flow, built from five claws joined by a pentagon and a 10-cycle. A prover has to exhibit a concrete orientation and edge labelling and check conservation at all 20 vertices. It is a genuine finite special case: the parent statement specialised to the flower snark J5 (which is bridgeless, so the hypothesis holds) implies it; the converse does not hold. The flow was verified here by an independent exact check (conservation mod 5 at every vertex, all labels in 1..4), and the graph was checked to be cubic and not 3-edge-colourable, i.e. a snark.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   W. T. Tutte, A contribution to the theory of chromatic polynomials (1954), the 5-flow conjecture (cited from memory); the flower snarks J_n are due to R. Isaacs (1975) (cited from memory). The 5-flow was found and checked here by a computer search (conservation and nonvanishing verified).

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem tutte_five_flow_flower_snark_five (G : SimpleGraph (Fin 20)) [DecidableRel G.Adj]
    (hG : ∀ a b : Fin 20, G.Adj a b ↔
      -- vertices: centre `c i = i`, `a i = 5 + i`, `b i = 10 + i`, `d i = 15 + i`
      ((a.val < 5 ∧ (b.val = a.val + 5 ∨ b.val = a.val + 10 ∨ b.val = a.val + 15)) ∨
       (b.val < 5 ∧ (a.val = b.val + 5 ∨ a.val = b.val + 10 ∨ a.val = b.val + 15)) ∨
       (5 ≤ a.val ∧ a.val < 10 ∧ 5 ≤ b.val ∧ b.val < 10 ∧
         (b.val - 5 = (a.val - 5 + 1) % 5 ∨ a.val - 5 = (b.val - 5 + 1) % 5)) ∨
       (10 ≤ a.val ∧ a.val < 15 ∧ 10 ≤ b.val ∧ b.val < 15 ∧
         ((b.val - 10 = a.val - 10 + 1 ∨ a.val - 10 = b.val - 10 + 1))) ∨
       (15 ≤ a.val ∧ a.val < 20 ∧ 15 ≤ b.val ∧ b.val < 20 ∧
         ((b.val - 15 = a.val - 15 + 1 ∨ a.val - 15 = b.val - 15 + 1))) ∨
       (a.val = 14 ∧ b.val = 15) ∨ (b.val = 14 ∧ a.val = 15) ∨
       (a.val = 19 ∧ b.val = 10) ∨ (b.val = 19 ∧ a.val = 10))) :
    ∃ (orient : G.edgeSet → Bool) (flow : G.edgeSet → ZMod 5),
      (∀ e, flow e ≠ 0) ∧
      ∀ v : Fin 20,
        ∑ e : G.edgeSet, (if orient e = true ∧ e.val.out.2 = v then flow e
          else if orient e = false ∧ e.val.out.1 = v then flow e else 0) =
        ∑ e : G.edgeSet, (if orient e = true ∧ e.val.out.1 = v then flow e
          else if orient e = false ∧ e.val.out.2 = v then flow e else 0) := by
  sorry

end LefebvreVariations
