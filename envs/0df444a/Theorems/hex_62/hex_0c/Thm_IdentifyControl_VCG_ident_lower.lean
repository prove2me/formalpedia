-- Prove2me | Theorems.hex_62.hex_0c.Thm_IdentifyControl_VCG_ident_lower
-- name    : IdentifyControl.VCG.ident_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:36:54.557552+00:00
-- url     : https://prove2.me/theorems/620c5d93-08bc-5218-a4d5-d7a1f9b623d3
-- title:
--   Identifying sets for the Theorem 4.4 gadget have at least $(\ell-1)n'$ arcs
-- statement:
--   Let $\bar G = (\bar V, \bar E)$ be an undirected graph, $\ell \in \mathbb N$, and let $G$ be the vertex-cover gadget digraph of the proof of Theorem 4.4. Its $s$-$t$-paths are $s \to u_e \to v_i \to t$ for an edge $e$, an end $v$ of $e$, and a copy $i \in [\ell]$. Let $n'$ be the number of non-isolated vertices of $\bar G$. Then every identifying set $S$ for $X^{\mathrm{path}}_{G,s,t}$ satisfies
--
--   $$
--   |S| \ge (\ell - 1)\, n' .
--   $$
--
--   This lower bound bears on the step of the proof of Theorem 4.4 asserting that a minimum identifying set has size at most $|E_s| + \ell k$, where $k$ is the minimum vertex cover size. For a loopless graph with an edge, $k \le n' - 1$, so
--
--   $$
--   (\ell - 1) n' - (|E_s| + \ell k) \ge \ell - n' - |\bar E| ,
--   $$
--
--   which is positive once $\ell > n' + |\bar E|$. Since the source takes $\ell = \lceil 4|\bar E|/\varepsilon \rceil$, the asserted bound fails for small $\varepsilon$, and the reduction does not yield the claimed approximation gap.
--
--   **Formalization Note** The graph $\bar G$ is `ends : Fin q → Fin p × Fin p` (loops allowed here) and the gadget is the definition `IdentifyControl_VCGadget`. The factor $\ell - 1$ uses truncated subtraction, so the bound is trivial for $\ell = 0$.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 4.4, p. 11 (PDF 12): lower bound refuting the claim 'the size of a minimum identifying set for X^path_{G,s,t} is at most |E_s| + l k'

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_63.hex_15.Def_IdentifyControl_VCGadget

set_option autoImplicit false

namespace IdentifyControl.VCG

theorem ident_lower {p q l : ℕ} (ends : Fin q → Fin p × Fin p) (S : Finset (Arc p q l))
    (hS : IsIdentifying ((vcG ends l).Xpath (sN p q l) (tN p q l)) S) :
    (l - 1) * (Finset.univ.filter
      (fun v : Fin p => ∃ e : Fin q, (ends e).1 = v ∨ (ends e).2 = v)).card ≤ S.card := by sorry

end IdentifyControl.VCG
