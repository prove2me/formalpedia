-- Prove2me | Theorems.hex_b0.hex_5f.Thm_RSGPaper_prop_2_3_vig_two_connected
-- name    : RSGPaper.prop_2_3_vig_two_connected
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-28T22:24:41.490578+00:00
-- url     : https://prove2.me/theorems/b05f70b9-9b1f-5f2d-ae2e-6350c7c3d170
-- title:
--   Components of a vertex involutive graph are trivial or $2$-connected
-- statement:
--   Let $G$ be a finite vertex involutive graph. Then every connected component of $G$ is either a single vertex or $2$-connected: it has at least three vertices and stays connected after deleting any one of its vertices.
--
--   The result transports cut vertices along vertex witnesses, an import of the transvection idea from symmetric spaces.
--
--   **Formalization Note** $2$-connectivity of a component $C$ is expressed as $|C|\ge3$ together with connectivity of the induced subgraph on $C\setminus\{x\}$ for each $x\in C$.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Proposition 2.3 (p. 4)

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure

open RSGRecognition

namespace RSGPaper

theorem prop_2_3_vig_two_connected {V : Type} [Finite V] (G : SimpleGraph V) (hG : IsVIG G) :
    ∀ v : V, (G.connectedComponentMk v).supp = {v} ∨
      (3 ≤ (G.connectedComponentMk v).supp.ncard ∧
        ∀ x ∈ (G.connectedComponentMk v).supp,
          (G.induce ((G.connectedComponentMk v).supp \ {x})).Connected) := by sorry

end RSGPaper
