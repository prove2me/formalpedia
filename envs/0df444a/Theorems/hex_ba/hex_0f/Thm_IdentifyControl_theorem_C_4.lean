-- Prove2me | Theorems.hex_ba.hex_0f.Thm_IdentifyControl_theorem_C_4
-- name    : IdentifyControl.theorem_C_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:57:40.97643+00:00
-- url     : https://prove2.me/theorems/ba0ff22c-07b8-50aa-bf48-b482540f0903
-- title:
--   Theorem C.4 — completing $\bar E$ to an identifying set for all $s$-$t$-paths is $\Sigma^p_2$-complete
-- statement:
--   The following problem is $\Sigma^p_2$-complete: given a digraph $D=(V,E)$ with $s,t\in V$, $\bar E\subseteq E$ and $k\in\mathbb N$, is there $S\subseteq E$ with $|S|\le k$ such that $S\cup\bar E$ is identifying for the incidence vectors of all $s$-$t$-paths of $D$? This holds even when restricted to instances where every $e\in\bar E$ lies on some $s$-$t$-path.
--
--   Differences from the source:
--   - encoding: Σᵖ₂-complete problem (a 'find' problem where printed) → the published BudgetCoreExchange.Sigma2Complete of the language of codes of yes-instances of the decision version (k in binary); reason: Σᵖ₂-completeness is a property of decision problems; codes as in IdentifyControl.Encoding
--   - reading: 'this holds even when restricted to instances where each e ∈ Ē lies on some s-t-path' → Σᵖ₂-hardness of the promise problem: every Σᵖ₂ language reduces in polynomial time by a reduction all of whose outputs satisfy the restriction (Sigma2HardOn); membership follows from that of the full problem; reason: the strongest standard reading, and what the reductions in Appendix C produce
--   - encoding: a digraph G = (V, E) → finite types V, E with tail and head maps (parallel arcs, antiparallel arcs and loops allowed); paths are simple and identified with their arc sets; reason: the paper's proofs use parallel arcs (Theorem 4.10) and simple paths; same instances
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Theorem C.4, p. 24 (PDF 25)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_84.hex_b5.Def_BudgetCoreExchange_Sigma2P
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity

set_option autoImplicit false

namespace IdentifyControl

/-- **Theorem C.4** (Klimm and Matuschke, arXiv:2602.16311v1, Theorem C.4, p. 24 (PDF 25)). The
following problem is `Σᵖ₂`-complete: given a digraph `D = (V, E)` with two vertices `s, t ∈ V`, a set
`Ē ⊆ E` and `k ∈ ℕ`, find a set `S ⊆ E` with `|S| ≤ k` such that `S ∪ Ē` is identifying for
`X := {1_P : P ∈ P}`, where `P` is the set of `s`-`t`-paths in `D`. This holds even when restricted to
instances where for each `e ∈ Ē` there is `P ∈ P` with `e ∈ P`.

**Formalization Note** The "find" problem is its decision version, on codes `CompletionInst.enc`.
Completeness is the published `BudgetCoreExchange.Sigma2Complete`; the restriction is stated as
hardness of the promise problem (`Sigma2HardOn`) with reductions whose outputs always satisfy it. -/
theorem theorem_C_4 :
    BudgetCoreExchange.Sigma2Complete
        (yesLang CompletionInst.enc (fun I : CompletionInst =>
          ∃ S : Finset (Fin I.G.arcs.length), S.card ≤ I.k ∧
            IsIdentifying (I.G.toDigraph.Xpath I.s I.t) (S ∪ I.Ebar))) ∧
      Sigma2HardOn CompletionInst.enc
        (fun I : CompletionInst => ∀ e ∈ I.Ebar, ∃ P, I.G.toDigraph.IsPath I.s I.t P ∧ e ∈ P)
        (fun I : CompletionInst =>
          ∃ S : Finset (Fin I.G.arcs.length), S.card ≤ I.k ∧
            IsIdentifying (I.G.toDigraph.Xpath I.s I.t) (S ∪ I.Ebar)) := by sorry

end IdentifyControl
