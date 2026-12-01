-- Prove2me | Theorems.hex_86.hex_40.Thm_RSGPaper_cor_5_4_transfer_with_generator_cap
-- name    : RSGPaper.cor_5_4_transfer_with_generator_cap
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T20:59:56.758407+00:00
-- url     : https://prove2.me/theorems/864010be-f14f-50af-91a7-9e1922abfa31
-- title:
--   Corollary 5.4 — Running-time transfer with at most n supplied generators
-- statement:
--   Fix $0<\varepsilon<4$. Consider connected vertex-transitive bipartite graphs of order $n\ge2$ with no nontrivial modules, with compatible vertex and edge systems separately, whose full automorphism group is a $2$-group of nilpotency class at most four. The input includes a binary chart containing the group and a list of at most $n$ generators for it. If a deterministic machine recognizes RSG on these inputs in time $2^{O((\log n)^{4-\varepsilon})}n^{O(1)}$, then a deterministic machine decides 3-SAT in time $2^{O((s+1)^{\max\{1/4,1-\varepsilon/4\}})}(|w|+1)^{O(1)}$, with $w$ the input encoding and $s$ its number of variables plus clauses.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, https://hexagonmath.org/2611.01261v2, Corollary 5.4

import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent

open RSGRecognition

namespace RSGPaper

theorem cor_5_4_transfer_with_generator_cap (ε : ℝ) (hε₀ : 0 < ε) (hε₄ : ε < 4) :
    (∃ (C : ℕ) (M : Turing.TM2ComputableAux Bool Bool) (dec : Word → Bool),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
        (ch : BinaryChart (Fin n)) (gens : List (Equiv.Perm (Fin n))),
        2 ≤ n → gens.length ≤ n → G.Connected → IsVertexTransitive G → G.IsBipartite → NoNontrivialModule G →
        IsPGroup 2 (GraphAut G) → upperCentralSeries (GraphAut G) 4 = ⊤ →
        HasSystem G IndexKind.vertex → HasSystem G IndexKind.edge →
        (∀ g ∈ GraphAut G, InChart ch g) → Subgroup.closure {g | g ∈ gens} = GraphAut G →
          (dec (chartInstanceWord G adj ch ++ permsWord gens) = true ↔ IsRSG G) ∧
          RunsWithin Computability.encodeBool M dec (chartInstanceWord G adj ch ++ permsWord gens)
            ((2 : ℝ) ^ ((C : ℝ) * Real.logb 2 n ^ (4 - ε)) * ((n : ℝ) + 1) ^ C)) →
      ThreeSATInTimeExp (max (1 / 4) (1 - ε / 4)) := by sorry

end RSGPaper
