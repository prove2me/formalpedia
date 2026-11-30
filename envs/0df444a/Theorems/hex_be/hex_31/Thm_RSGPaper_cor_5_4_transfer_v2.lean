-- Prove2me | Theorems.hex_be.hex_31.Thm_RSGPaper_cor_5_4_transfer_v2
-- name    : RSGPaper.cor_5_4_transfer_v2
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-29T03:08:38.137137+00:00
-- url     : https://prove2.me/theorems/be31cf0e-85c8-50a5-a5fd-13a1111dec9f
-- title:
--   Faster recognition on the reduction family transfers to subexponential 3-SAT
-- statement:
--   Fix $0<\varepsilon<4$. Suppose that some deterministic algorithm decides RSG recognition on the following instances: a graph $G$ of order $n\ge 2$ together with a binary chart containing $\operatorname{Aut}(G)$ and a list of generators of $\operatorname{Aut}(G)$, where $G$ is connected, vertex-transitive and bipartite, has no nontrivial modules, has $\operatorname{Aut}(G)$ a $2$-group of nilpotency class at most $4$, and admits compatible vertex and edge systems. Suppose it runs within
--
--   $$2^{C(\log_2 n)^{4-\varepsilon}}\cdot (n+1)^C$$
--
--   steps for some constant $C$. Then $3$-SAT is decidable in time
--
--   $$2^{O\left(s^{\max\{1/4,\;1-\varepsilon/4\}}\right)}\cdot|w|^{O(1)},$$
--
--   where $s$ is the number of variables plus clauses and $|w|$ is the input length.
--
--   This is the transfer of Corollary 5.4. The recognizer only needs to be correct and fast on graphs with the properties that Theorem 5.2 guarantees for its outputs, with the chart and the automorphism generators supplied.
--
--   **Formalization Note** The factor $(n+1)^C$ lets the recognizer read its input, which has at least $n^2$ bits. For $\varepsilon\le 3$ it is absorbed into $2^{O((\log n)^{4-\varepsilon})}$, and for $3<\varepsilon<4$ it keeps the hypothesis satisfiable. "The reduction family" of the source is represented by the class of instances having every property that Theorem 5.2 guarantees for its outputs; this class contains all outputs of the reduction. The instance word is the framed graph word, then the chart word, then the generator list. Algorithms are deterministic finite multi-stack machines (Mathlib's `TM2`), counted in machine steps. Since variable indices in the formula encoding can be arbitrarily large, the $3$-SAT bound carries a factor polynomial in the input length, and $s+1$ replaces $s$ so that the bound is positive at $s=0$. This version replaces `RSGPaper.cor_5_4_transfer`, which assumed a recognizer that is correct and fast on all graphs.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Corollary 5.4, second sentence (p. 11), with the reduction family of Theorem 5.2

import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent

open RSGRecognition

namespace RSGPaper

theorem cor_5_4_transfer_v2 (ε : ℝ) (hε₀ : 0 < ε) (hε₄ : ε < 4) :
    (∃ (C : ℕ) (M : Turing.TM2ComputableAux Bool Bool) (dec : Word → Bool),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
        (ch : BinaryChart (Fin n)) (gens : List (Equiv.Perm (Fin n))),
        2 ≤ n → G.Connected → IsVertexTransitive G → G.IsBipartite → NoNontrivialModule G →
        IsPGroup 2 (GraphAut G) → upperCentralSeries (GraphAut G) 4 = ⊤ →
        HasSystem G IndexKind.vertex → HasSystem G IndexKind.edge →
        (∀ g ∈ GraphAut G, InChart ch g) → Subgroup.closure {g | g ∈ gens} = GraphAut G →
          (dec (chartInstanceWord G adj ch ++ permsWord gens) = true ↔ IsRSG G) ∧
          RunsWithin Computability.encodeBool M dec (chartInstanceWord G adj ch ++ permsWord gens)
            ((2 : ℝ) ^ ((C : ℝ) * Real.logb 2 n ^ (4 - ε)) * ((n : ℝ) + 1) ^ C)) →
      ThreeSATInTimeExp (max (1 / 4) (1 - ε / 4)) := by sorry

end RSGPaper
