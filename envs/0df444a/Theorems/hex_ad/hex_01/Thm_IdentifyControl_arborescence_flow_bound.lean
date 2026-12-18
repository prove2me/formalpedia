-- Prove2me | Theorems.hex_ad.hex_01.Thm_IdentifyControl_arborescence_flow_bound
-- name    : IdentifyControl.arborescence_flow_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:53:34.213054+00:00
-- url     : https://prove2.me/theorems/ad01c4c3-1ef4-598c-9b36-c60a0150d575
-- title:
--   Arborescence complements give small flow-identifying sets (proof of Theorem 4.6)
-- statement:
--   **Arborescence bound behind Theorem 4.6.** Let $G=(V,E)$ be a directed acyclic graph with nodes $s,t\in V$. Let $E'\subseteq E$ be the set of arcs that lie on some $s$-$t$-path. Let $T\subseteq E'$ be a set of arcs such that
--
--   1. no two distinct arcs of $T$ have the same head, and
--   2. every node that is the head of an arc of $E'$ is the head of some arc of $T$.
--
--   So $T$ is an arborescence rooted at $s$ spanning the nodes covered by $E'$. Put $S':=E'\setminus T$. Then $S'$ is identifying both for the unit $s$-$t$-flows $X^{\mathrm{flow}}_{G,s,t}$ and for the $s$-$t$-paths $X^{\mathrm{path}}_{G,s,t}$. Moreover, for every set $S\subseteq E$ that is identifying for $X^{\mathrm{path}}_{G,s,t}$,
--
--   $$
--   2\,|S'|\;\le\;(|S|+1)\,|S| .
--   $$
--
--   This is the statement established in the proof of Theorem 4.6, where an arbitrary arborescence $T$ rooted at $s$ is fixed after deleting the arcs on no $s$-$t$-path. Since the bound holds for every such $T$, any arborescence that can be computed efficiently yields the $\sqrt{|E|}$-approximation of Corollary 4.7.
--
--   **Formalization Note** $E'$ is written as "$e$ lies on some $s$-$t$-path"; $S'$ is passed as a set `F` characterised by its membership condition.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 4.6, pp. 12-13 (PDF 13-14), and Appendix B (Claims 4.8, 4.9); used in Corollary 4.7, p. 12

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph

set_option autoImplicit false

namespace IdentifyControl

theorem arborescence_flow_bound {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Digraph V E) (hG : G.IsDAG) (s t : V) (T : Finset E)
    (hT : ∀ e ∈ T, ∃ P, G.IsPath s t P ∧ e ∈ P)
    (huniq : ∀ e ∈ T, ∀ e' ∈ T, G.head e = G.head e' → e = e')
    (hcover : ∀ e, (∃ P, G.IsPath s t P ∧ e ∈ P) → ∃ e' ∈ T, G.head e' = G.head e)
    (F : Finset E) (hF : ∀ e, e ∈ F ↔ (∃ P, G.IsPath s t P ∧ e ∈ P) ∧ e ∉ T)
    (S : Finset E) (hS : IsIdentifying (G.Xpath s t) S) :
    IsIdentifying (G.Xflow s t) F ∧ IsIdentifying (G.Xpath s t) F ∧
      2 * F.card ≤ (S.card + 1) * S.card := by sorry

end IdentifyControl
