-- Prove2me | Theorems.hex_94.hex_06.Thm_IdentifyControl_theorem_C_2
-- name    : IdentifyControl.theorem_C_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:57:37.661574+00:00
-- url     : https://prove2.me/theorems/9406918b-31e7-5f77-ada0-90d2ae9f581d
-- title:
--   Theorem C.2 — completing $\bar E$ to an identifying set for forbidden-pair paths in a DAG is $\Sigma^p_2$-complete
-- statement:
--   The following problem is $\Sigma^p_2$-complete: given a DAG $D=(V,E)$ with $s,t\in V$, a family $\mathcal F$ of two-element arc sets, $\bar E\subseteq E$ and $k\in\mathbb N$, is there $S\subseteq E$ with $|S|\le k$ such that $S\cup\bar E$ is identifying for $X=\{\mathbf 1_P: P\in P_{\mathcal F}\}$? This holds even when restricted to instances where every arc lies on some $P\in P_{\mathcal F}$ and $F\cap\bar E\neq\emptyset$ for every $F\in\mathcal F$.
--
--   Differences from the source:
--   - encoding: Σᵖ₂-complete problem (a 'find' problem where printed) → the published BudgetCoreExchange.Sigma2Complete of the language of codes of yes-instances of the decision version (k in binary); reason: Σᵖ₂-completeness is a property of decision problems; codes as in IdentifyControl.Encoding
--   - reading: 'this holds even when restricted to instances where every e lies on some P ∈ P_F and F ∩ Ē ≠ ∅ for each F ∈ F' → Σᵖ₂-hardness of the promise problem: every Σᵖ₂ language reduces in polynomial time by a reduction all of whose outputs satisfy the restriction (Sigma2HardOn); membership follows from that of the full problem; reason: the strongest standard reading, and what the reductions in Appendix C produce
--   - encoding: the input is a directed acyclic graph → the yes-language consists of codes of DAG instances with a solution; the restricted reductions output DAG instances; reason: the problem is defined on DAG inputs only
--   - encoding: a digraph G = (V, E) → finite types V, E with tail and head maps (parallel arcs, antiparallel arcs and loops allowed); paths are simple and identified with their arc sets; reason: the paper's proofs use parallel arcs (Theorem 4.10) and simple paths; same instances
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Theorem C.2, p. 22 (PDF 23)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_84.hex_b5.Def_BudgetCoreExchange_Sigma2P
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity

set_option autoImplicit false

namespace IdentifyControl

/-- **Theorem C.2** (Klimm and Matuschke, arXiv:2602.16311v1, Theorem C.2, p. 22 (PDF 23)). The
following problem is `Σᵖ₂`-complete: given a directed acyclic graph `D = (V, E)` with two vertices
`s, t ∈ V`, a set `𝓕 ⊆ (E choose 2)`, a set `Ē ⊆ E` and `k ∈ ℕ`, find a set `S ⊆ E` with `|S| ≤ k`
such that `S ∪ Ē` is identifying for `X := {1_P : P ∈ P_𝓕}`. This holds even when restricted to
instances where for each `e ∈ E` there is `P ∈ P_𝓕` with `e ∈ P` and, in addition, `F ∩ Ē ≠ ∅` for
each `F ∈ 𝓕`.

**Formalization Note** The "find" problem is its decision version (is there such an `S`?), on codes
`FPIdInst.enc`; the input is required to be a DAG, so the yes-language consists of codes of DAG
instances with a solution. Completeness is the published `BudgetCoreExchange.Sigma2Complete`; the
restriction is stated as hardness of the promise problem (`Sigma2HardOn`) with reductions whose
outputs always satisfy it. -/
theorem theorem_C_2 :
    BudgetCoreExchange.Sigma2Complete
        (yesLang FPIdInst.enc (fun I : FPIdInst => I.G.toDigraph.IsDAG ∧
          ∃ S : Finset (Fin I.G.arcs.length), S.card ≤ I.k ∧
            IsIdentifying (I.G.toDigraph.XvalidPath I.s I.t I.pairs) (S ∪ I.Ebar))) ∧
      Sigma2HardOn FPIdInst.enc
        (fun I : FPIdInst => I.G.toDigraph.IsDAG ∧
          (∀ e, ∃ P, I.G.toDigraph.IsValidPath I.s I.t I.pairs P ∧ e ∈ P) ∧
          ∀ f ∈ I.pairs, (f ∩ I.Ebar).Nonempty)
        (fun I : FPIdInst => I.G.toDigraph.IsDAG ∧
          ∃ S : Finset (Fin I.G.arcs.length), S.card ≤ I.k ∧
            IsIdentifying (I.G.toDigraph.XvalidPath I.s I.t I.pairs) (S ∪ I.Ebar)) := by sorry

end IdentifyControl
