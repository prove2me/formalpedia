-- Prove2me | Theorems.hex_c5.hex_cc.Thm_RSGPaper_thm_5_2_fourth_root_reduction_with_generator_cap
-- name    : RSGPaper.thm_5_2_fourth_root_reduction_with_generator_cap
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T20:59:56.613173+00:00
-- url     : https://prove2.me/theorems/c5ccc188-8817-583f-9304-b19c414e438d
-- title:
--   Theorem 5.2 — Fourth-root reduction with at most n automorphism generators
-- statement:
--   Given a 3-CNF formula with $s$ variables plus clauses and encoding $w$, deterministic machines construct the graph and supply its binary chart and a generating list for its full automorphism group in time $2^{O((s+1)^{1/4})}(|w|+1)^{O(1)}$. The graph has order $2\le n\le 2^{O((s+1)^{1/4})}$ and the list has length at most $n$. The graph is connected, vertex-transitive and bipartite, has no nontrivial modules, and admits compatible vertex and edge systems separately. Its full automorphism group is a $2$-group of nilpotency class at most four. The graph is RSG exactly when the formula is satisfiable.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, https://hexagonmath.org/2611.01261v2, Theorem 5.2

import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent

open RSGRecognition

namespace RSGPaper

theorem thm_5_2_fourth_root_reduction_with_generator_cap :
    ∃ (C : ℕ) (M₁ M₂ : Turing.TM2ComputableAux Bool Bool) (reduce supply : Word → Word),
      ∀ φ : Formula,
        let T : ℝ := (2 : ℝ) ^ ((C : ℝ) * ((formulaSize φ : ℝ) + 1) ^ (1 / 4 : ℝ)) *
          (((formulaWord φ).length : ℝ) + 1) ^ C
        RunsWithin id M₁ reduce (formulaWord φ) T ∧
        RunsWithin id M₂ supply (formulaWord φ) T ∧
        ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
          (ch : BinaryChart (Fin n)) (gens : List (Equiv.Perm (Fin n))),
          reduce (formulaWord φ) = graphWord G adj ∧
          supply (formulaWord φ) = chartWord ch ++ permsWord gens ∧
          2 ≤ n ∧ gens.length ≤ n ∧
          (n : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * ((formulaSize φ : ℝ) + 1) ^ (1 / 4 : ℝ)) ∧
          G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧
          (IsRSG G ↔ Satisfiable φ) ∧
          NoNontrivialModule G ∧
          IsPGroup 2 (GraphAut G) ∧ upperCentralSeries (GraphAut G) 4 = ⊤ ∧
          HasSystem G IndexKind.vertex ∧ HasSystem G IndexKind.edge ∧
          (∀ g ∈ GraphAut G, InChart ch g) ∧
          Subgroup.closure {g | g ∈ gens} = GraphAut G := by sorry

end RSGPaper
