-- Prove2me | Theorems.hex_59.hex_f0.Thm_IdentifyControl_bundle_gadget_correct
-- name    : IdentifyControl.bundle_gadget_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:07:28.923466+00:00
-- url     : https://prove2.me/theorems/59f0abb9-3f2f-547f-b0f5-6643b885b6cb
-- title:
--   Claims C.9 and C.10 — the bundle gadget reduces Theorem C.4 to Theorem 4.11
-- statement:
--   Let $(D, s, t, \bar E, k)$ be an instance of the problem of Theorem C.4: $D = (V, E)$ is a digraph, $s, t \in V$, $\bar E \subseteq E$ and $k \in \mathbb N$. Assume that every arc of $\bar E$ lies on some $s$-$t$-path of $D$. Let $(D', s, t, k + 2|\bar E|)$ be the instance obtained by the bundle gadget: every arc $e = (u, v) \in \bar E$ is replaced by two new nodes $u_e, v_e$ and the arcs $B_e = \{(u,u_e), (u,v_e), (u_e,v_e), (u_e,v), (v_e,v)\}$.
--
--   Write $X$ and $X'$ for the sets of incidence vectors of the $s$-$t$-paths in $D$ and in $D'$. Then
--
--   $$
--   \exists\, S \subseteq E:\ |S| \le k \ \text{ and } S \cup \bar E \text{ is identifying for } X
--   \quad\Longleftrightarrow\quad
--   \exists\, S' \subseteq E':\ |S'| \le k + 2|\bar E| \ \text{ and } S' \text{ is identifying for } X'.
--   $$
--
--   The forward direction is Claim C.9: if $S \cup \bar E$ is identifying for $X$, then $(S \setminus \bar E) \cup \{(u,u_e), (v_e,v) : e = (u,v) \in \bar E\}$ is identifying for $X'$. The backward direction is Claim C.10: every identifying set $S'$ for $X'$ contains at least two arcs of every gadget $B_e$, and $(S' \cap E) \cup \bar E$ is identifying for $X$.
--
--   Together with the polynomial running time of the construction, this is the reduction from the problem of Theorem C.4 to the problem of Theorem 4.11 in the proof of Theorem 4.11.
--
--   **Formalization Note** The instance $(D', s, t, k + 2|\bar E|)$ is `bundleInst I` from the definition `IdentifyControl_BundleGadget`; in it the arcs of $E \setminus \bar E$ are kept (as arcs $5j$), together with loops at isolated nodes that lie on no path.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, proof of Theorem 4.11, Claims C.9 and C.10, pp. 27-28 (PDF 28-29)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_84.hex_b5.Def_BudgetCoreExchange_Sigma2P
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity
import Definitions.hex_23.hex_27.Def_IdentifyControl_BundleGadget

set_option autoImplicit false

namespace IdentifyControl

theorem bundle_gadget_correct (I : CompletionInst)
    (hR : ∀ e ∈ I.Ebar, ∃ P, I.G.toDigraph.IsPath I.s I.t P ∧ e ∈ P) :
    (∃ S : Finset (Fin I.G.arcs.length), S.card ≤ I.k ∧
        IsIdentifying (I.G.toDigraph.Xpath I.s I.t) (S ∪ I.Ebar)) ↔
      ∃ S' : Finset (Fin (bundleInst I).G.arcs.length), S'.card ≤ (bundleInst I).k ∧
        IsIdentifying ((bundleInst I).G.toDigraph.Xpath (bundleInst I).s (bundleInst I).t) S' := by sorry

end IdentifyControl
